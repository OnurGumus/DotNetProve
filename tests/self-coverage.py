"""Check the actual verdicts before updating or comparing the self-proof snapshot."""
import json
import sys

# These definitions exist only in proof builds. Count production methods
# once by full signature, regardless of native width and contract count.
references = {
    "DotNetProve.Core.ConstantBits::ReferenceMask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::ReferenceSignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.ConstantBits::ReferenceCanFold(UInt64,UInt64,Int32)Boolean",
    "DotNetProve.Core.DecodeRules::EncodedSize(Int32)Int32",
    "DotNetProve.Core.IntegerConversions::EncodedBits(Int32,Int32)Int32",
}
callers = {
    "CallerProofs::CoverageEvidence(String,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Status(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)String",
        "DotNetProve.Core.OutcomePolicy::ConditionalCoverage(String,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::EditorProof(Int32,Boolean,Boolean,String)Boolean",
    },
    "CallerProofs::FailureEvidence(Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ProofRules::CanInfer(Boolean,String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.ProofRules::ExpectedFailure(Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::WitnessWord(UInt64,Int32,Int32)Boolean": {
        "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
        "DotNetProve.Core.ConstantEvaluator::Normalize(UInt64,Int32)UInt64",
        "DotNetProve.Core.QueryRules::Magnitude(UInt64,Int32)UInt64",
        "DotNetProve.Core.QueryRules::NegativeBound(Int32,Int32)UInt64",
    },
    "CallerProofs::WorkerMemory(Int64,Int32)Boolean": {
        "DotNetProve.Core.SolverRules::DefaultMemoryMb(Int64,Int32)Int32",
    },
    "CallerProofs::StatusPrecedence(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Status(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)String",
    },
    "CallerProofs::ZeroOperand(Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ConstantBits::FoldZero(String,Boolean,Boolean)ZeroFold",
        "DotNetProve.Core.InstructionSemantics::BinaryOperator(Int32)String",
    },
    "CallerProofs::ShiftBit(Int32,UInt64,UInt64,Int32,Int32)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
        "DotNetProve.Core.ConstantEvaluator::Shift(UInt64,UInt64,Int32,String)UInt64",
        "DotNetProve.Core.InstructionSemantics::ShiftOperator(Int32)String",
    },
    "CallerProofs::BitwiseInstruction(Int32,UInt64,UInt64)Boolean": {
        "DotNetProve.Core.InstructionSemantics::BinaryOperator(Int32)String",
        "DotNetProve.Core.WordOperations::Bitwise(UInt64,UInt64,String)UInt64",
    },
    "CallerProofs::DivisionGuards(Int32)Boolean": {
        "DotNetProve.Core.InstructionSemantics::BinaryOperator(Int32)String",
        "DotNetProve.Core.InstructionSemantics::DivisionChecks(Int32)Int32",
    },
    "CallerProofs::ZeroDividend(UInt64,Int32,Boolean)Boolean": {
        "DotNetProve.Core.ConstantBits::CanFoldSignedDivision(UInt64,UInt64,Int32)Boolean",
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.WordOperations::DivideWords(UInt64,UInt64,Int32,Boolean)UInt64",
    },
    "CallerProofs::DivideByOneOrTwo(UInt64,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.WordOperations::UnsignedDivision(UInt64,UInt64,Boolean)UInt64",
    },
    "CallerProofs::CheckedInstruction(Int32)Boolean": {
        "DotNetProve.Core.InstructionSemantics::CheckedOperator(Int32)String",
        "DotNetProve.Core.InstructionSemantics::CheckedSigned(Int32)Boolean",
    },
    "CallerProofs::ComparisonInstruction(Int32)Boolean": {
        "DotNetProve.Core.InstructionSemantics::BranchOperator(Int32)String",
        "DotNetProve.Core.InstructionSemantics::ComparisonOperator(Int32)String",
    },
    "CallerProofs::MissingKeyBudget(Boolean,Boolean,Int32,Boolean)Boolean": {
        "DotNetProve.Core.TableRules::CountLimit(Boolean,Boolean,Int32)Int32",
        "DotNetProve.Core.TableRules::EntryBits(Boolean,Int32)Int32",
    },
    "CallerProofs::TableSlots(Boolean,Boolean,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.TableRules::SupportedSlot(Boolean,Boolean,Int32,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::TableReceiver(Int32,Boolean,Boolean,Boolean,Int32,Boolean)Boolean": {
        "DotNetProve.Core.IlRules::CallPops(Int32,Boolean,Int32)Int32",
        "DotNetProve.Core.TableRules::ArgumentCount(Int32,Boolean,Boolean)Int32",
        "DotNetProve.Core.TableRules::ValidSignature(Int32,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::TableOperands(String,Boolean,Int32)Boolean": {
        "DotNetProve.Core.TableRules::KeyOperation(String,Int32,Boolean)Boolean",
        "DotNetProve.Core.TableRules::ReadsValue(String,Int32)Boolean",
    },
    "CallerProofs::TableAllocation(String)Boolean": {
        "DotNetProve.Core.TableRules::KeyOperation(String,Int32,Boolean)Boolean",
        "DotNetProve.Core.TableRules::MayAllocate(String,Boolean)Boolean",
        "DotNetProve.Core.TableRules::ReadsValue(String,Int32)Boolean",
    },
    "CallerProofs::TableWrite(Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.IlRules::CallPushes(Boolean,Int32)Int32",
        "DotNetProve.Core.TableRules::ReportsChange(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::InitializerHandles(Int32,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::InitializerToken(Int32,Int32)Boolean",
    },
    "CallerProofs::InitializerStorage(Int32,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ByteRanges::StaticData(Int32,Int32,Boolean)Boolean",
        "DotNetProve.Core.InitializerRules::DataField(Int32,Boolean)Boolean",
        "DotNetProve.Core.InitializerRules::StaticStorage(Int32,Int32)Boolean",
    },
    "CallerProofs::InitializerBlob(Int32,Boolean,Int32,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::Blob(Int32,Boolean,Int32,Int32,Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.InitializerRules::BlobLayout(Int32)Boolean",
    },
    "CallerProofs::InitializerWindow(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::CanRead(Int32,Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ByteRanges::InBounds(UInt64,Int32,UInt64)Boolean",
    },
    "CallerProofs::InitializerLookup(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::Middle(Int32,Int32)Int32",
        "DotNetProve.Core.ByteRanges::RightHalf(Int32,Int32)Int32",
    },
    "CallerProofs::MemoryWindow(UInt64,Int32,UInt64)Boolean": {
        "DotNetProve.Core.ByteRanges::InBounds(UInt64,Int32,UInt64)Boolean",
        "DotNetProve.Core.WordOperations::Compare(String,UInt64,UInt64,Int32)Boolean",
        "DotNetProve.Core.ExecutionRules::ComparisonKind(String)Int32",
    },
    "CallerProofs::ScaledRegion(UInt64,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::KnownBytes(UInt64,Int32)Int64",
        "DotNetProve.Core.ByteRanges::FitsOffset(UInt64,Int32)Boolean",
        "DotNetProve.Core.WordOperations::Product(UInt64,UInt64)UInt64",
    },
    "CallerProofs::DecimalStore(UInt64,UInt64,Int32)Boolean": {
        "DotNetProve.Core.MemoryRanges::DecimalOverlap(UInt64,UInt64)Boolean",
    },
    "CallerProofs::TextSlice(Int32,Int32,UInt64,UInt64,Int32,Int32)Boolean": {
        "DotNetProve.Core.StorageLayout::SameSpan(Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.TextMemory::Bytes(Int32)UInt64",
    },
    "CallerProofs::ConcatCapacity(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.StorageLimits::ConcatLimit(Int32)UInt64",
        "DotNetProve.Core.TextMemory::Bytes(Int32)UInt64",
        "DotNetProve.Core.WordOperations::WrapOffset(UInt64,Int32)UInt64",
    },
    "CallerProofs::InlineChecks(Boolean,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.ProofRules::ChecksAt(BodyChecks,Int32,Int32)BodyChecks",
    },
    "CallerProofs::PendingObligation(Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ProofRules::Obligation(Boolean,Boolean,Int32)ObligationAction",
    },
    "CallerProofs::ConcreteTrace(Int32,Int32,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ProofRules::AbstractComparison(Boolean,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ProofRules::ConcreteMachine(Int32,Int32,Boolean,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.WorkerRules::ConcreteExecution(Int32,Int32,Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::InductionEntry(Int32,Int32,Int32,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ExecutionRules::CheckMeasure(Boolean,Boolean,Int32,Boolean)Boolean",
        "DotNetProve.Core.ProofRules::LoopContext(Int32,Int32,Int32,Int32,Boolean)Boolean",
    },
    "CallerProofs::AliasCoverage(String,String,String)Boolean": {
        "DotNetProve.Core.InputCases::Union(Reachability,Reachability)Reachability",
        "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
    },
    "CallerProofs::AliasGuard(String,String,String,String)Boolean": {
        "DotNetProve.Core.InputCases::Union(Reachability,Reachability)Reachability",
        "DotNetProve.Core.ProofRules::Redundant(Reachability,Reachability)Boolean",
        "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
    },
    "CallerProofs::RedundantGuard(String,String)Boolean": {
        "DotNetProve.Core.ProofRules::Redundant(Reachability,Reachability)Boolean",
        "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
    },
    "CallerProofs::CoverageSeverity(String,Boolean)Boolean": {
        "DotNetProve.Core.ProofRules::ErrorDiagnostic(String)Boolean",
        "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
    },
    "CallerProofs::ProofWave(Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.ProofRules::WorkerCount(Int32,Int32,Boolean)Int32",
    },
    "CallerProofs::SmallWitness(Boolean,Boolean,Boolean,Boolean,Boolean,Int32,Boolean,Int32,Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.EvidenceRules::PreferSmall(Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.EvidenceRules::SimpleWord(Boolean,Boolean,Int32)Boolean",
        "DotNetProve.Core.EvidenceRules::SmallInputs(Boolean,Int32,Boolean,Int32)Boolean",
    },
    "CallerProofs::RepeatedFailure(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.EvidenceRules::Duplicate(Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.EvidenceRules::Explain(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::MethodCandidate(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.CandidateRules::Comparison(Boolean,Int32,Int32)Boolean",
        "DotNetProve.Core.CandidateRules::Target(Int32,Int32,Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::CandidateSignature(String,Boolean)Boolean": {
        "DotNetProve.Core.CandidateRules::InputType(String,Boolean)Boolean",
        "DotNetProve.Core.CandidateRules::ResultType(String,Boolean)Boolean",
        "DotNetProve.Core.PrimitiveRules::Integral(String)Boolean",
        "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
        "DotNetProve.Core.CandidateRules::Scalar(String)Boolean",
    },
    "CallerProofs::ArithmeticCandidate(Int32,Int32,Int32,String)Boolean": {
        "DotNetProve.Core.CandidateRules::ObserveArithmetic(Int32,Int32,Int32,String)Boolean",
        "DotNetProve.Core.SuggestionRules::ArithmeticSymbol(String)String",
        "DotNetProve.Core.ExecutionRules::CanWrap(String)Boolean",
        "DotNetProve.Core.ExecutionRules::ObserveConstant(Int32,Boolean,Boolean,Boolean,Int32)Boolean",
        "DotNetProve.Core.ExecutionRules::TraceArithmetic(String)Boolean",
    },
    "CallerProofs::EntryConstants(Int32,Boolean,Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ExecutionRules::ObserveConstant(Int32,Boolean,Boolean,Boolean,Int32)Boolean",
    },
    "CallerProofs::ComparisonTrace(Boolean,String)Boolean": {
        "DotNetProve.Core.ExecutionRules::TraceArithmetic(String)Boolean",
        "DotNetProve.Core.ExecutionRules::TraceComparison(Boolean,String)Boolean",
    },
    "CallerProofs::ReferenceOperands(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ExecutionRules::NullReference(Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.ExecutionRules::ReferenceCollection(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ProductPrecision(Int32)Boolean": {
        "DotNetProve.Core.OverflowMath::ExactArithmeticWidth(Int32)Int32",
        "DotNetProve.Core.OverflowMath::ArithmeticBits(Int32,Boolean)Int32",
    },
    "CallerProofs::UnsignedPrecision(Int32)Boolean": {
        "DotNetProve.Core.ExecutionRules::UnsignedFloatWidth(Int32)Int32",
    },
    "CallerProofs::NativeStackBase(Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ExecutionRules::KeepStackAddress(Int32,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::DeadlockTrace(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WaitGraph::firstRepeat(Int32,Int32,Int32,Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::CycleStart(Int32,Int32,Int32,Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::Owner(Int32,Int32,Int32,Int32,Int32)Int32",
    },
    "CallerProofs::SelectedCycle(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WaitGraph::FirstCycle(Int32,Int32,Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::CycleStart(Int32,Int32,Int32,Int32,Int32)Int32",
    },
    "CallerProofs::CycleSearch(Int32,Int32)Boolean": {
        "DotNetProve.Core.ScheduleReduction::ValidWorkers(Int32,Boolean)Boolean",
        "DotNetProve.Core.WaitGraph::CanCycle(Int32,Int32)Boolean",
    },
    "CallerProofs::MonitorStack(Int32,Boolean)Boolean": {
        "DotNetProve.Core.WaitGraph::GateIndex(Int32,Boolean)Int32",
        "DotNetProve.Core.WorkerRules::ArgumentStart(Int32,Int32)Int32",
    },
    "CallerProofs::MonitorOwner(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WaitGraph::BlockingOwner(Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::Enter(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::Release(Int32,Int32,Int32)Int32",
    },
    "CallerProofs::MonitorRelease(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WaitGraph::BlockingOwner(Int32,Int32)Int32",
        "DotNetProve.Core.WaitGraph::Release(Int32,Int32,Int32)Int32",
    },
    "CallerProofs::RunnableSibling(Int32,Int32,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.WorkerDispatch::Candidates(Int32,Int32,Int32,Boolean)Int32",
        "DotNetProve.Core.WorkerRules::ContainsWorker(Int32,Int32)Boolean",
    },
    "CallerProofs::WakeConflict(Int32,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.WorkerDispatch::Defer(Int32,Int32,Boolean,Int32)Int32",
        "DotNetProve.Core.WorkerRules::ContainsWorker(Int32,Int32)Boolean",
    },
    "CallerProofs::SharedBytes(Int32,Int32,Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean": {
        "DotNetProve.Core.ScheduleReduction::Independent(Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean",
        "DotNetProve.Core.WorkerDispatch::Independent(Int32,Int32,Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean",
    },
    "CallerProofs::LocalPriority(Int32,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.IlRules::DirectBranch(Int32)Boolean",
        "DotNetProve.Core.IlRules::WorkerInstruction(Int32)Boolean",
        "DotNetProve.Core.ScheduleSteps::FirstLocal(Int32,Int32)Int32",
        "DotNetProve.Core.ScheduleSteps::LocalInstruction(Int32,Boolean,Boolean)Boolean",
    },
    "CallerProofs::WorkerEntry(Int32,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.IlRules::DirectBranch(Int32)Boolean",
        "DotNetProve.Core.ScheduleSteps::CrossesEntry(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ScheduleSteps::ForkSetup(Boolean,Boolean,Int32)Boolean",
    },
    "CallerProofs::ReleaseOnLeave(Boolean,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WorkerDispatch::ExitRegion(Boolean,Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::AtomicOperands(String,Int32,Int32)Boolean": {
        "DotNetProve.Core.ScheduleSteps::AtomicArity(String)Int32",
        "DotNetProve.Core.WorkerDispatch::AtomicField(String,Int32,Int32)Int32",
    },
    "CallerProofs::AtomicResult(String)Boolean": {
        "DotNetProve.Core.ScheduleSteps::AtomicArity(String)Int32",
        "DotNetProve.Core.WorkerDispatch::Updated(String)Boolean",
        "DotNetProve.Core.WorkerRules::AtomicOperation(String)String",
    },
    "CallerProofs::WorkerSignature(Boolean,Int32,Int32,Boolean,String)Boolean": {
        "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
        "DotNetProve.Core.WorkerDispatch::Synchronization(Boolean,Int32,Int32,String)Boolean",
        "DotNetProve.Core.WorkerRules::SpecSignature(Boolean,Int32,Int32,Boolean)Boolean",
    },
    "CallerProofs::WorkerBody(Int32,Int32,Boolean,Boolean,Boolean,String,Boolean)Boolean": {
        "DotNetProve.Core.WorkerDispatch::WorkerResult(String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.WorkerRules::InlineWorker(Int32,Int32,Boolean,String,Boolean)Boolean",
        "DotNetProve.Core.WorkerRules::WorkerCall(Int32,Int32,Boolean,Boolean)Boolean",
    },
    "CallerProofs::WorkerJoin(String,Boolean)Boolean": {
        "DotNetProve.Core.ScheduleSteps::CopyResults(String,String)Boolean",
        "DotNetProve.Core.WorkerDispatch::WorkerResult(String,Boolean,Boolean)Boolean",
    },
    "CallerProofs::BuilderAction(Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ScheduleSteps::BuilderReady(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ScheduleEvidence(Int32,Int32,Int32,Int32,Int32,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.WorkerRules::Complete(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.WorkerRules::ConcreteExecution(Int32,Int32,Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ProductCeiling(Int32,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::ProductLimit(Int32,Int32)UInt64",
    },
    "CallerProofs::LocalBudget(Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::LocalSeconds(Int32)Int32",
        "DotNetProve.Core.SolverProtocol::QuantifiedSeconds(Int32,Int32)Int32",
    },
    "CallerProofs::SearchBudget(Boolean,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::MillisecondBudget(Boolean,Int32)Int32",
        "DotNetProve.Core.QueryPlan::ReplaySeconds(Boolean,Int32)Int32",
    },
    "CallerProofs::DecimalTrial(Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::CoverageBudget(Int32,Boolean,Boolean)Int32",
        "DotNetProve.Core.QueryRules::TrialBudget(Int32,Boolean,Int32)Int32",
    },
    "CallerProofs::PartialEvidence(String,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.QueryPlan::KeepLocal(String)Boolean",
        "DotNetProve.Core.QueryPlan::Recheck(String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.QueryRules::CanRefine(String,Boolean)Boolean",
        "DotNetProve.Core.QueryRules::TrialWitness(String)Boolean",
    },
    "CallerProofs::LocalEligibility(Boolean,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.SolverRules::LocalInstances(Boolean,Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::CacheRecords(Int64,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::ReadCache(Int64,Int32)Boolean",
    },
    "CallerProofs::CacheModes(Boolean,Boolean,Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.SolverProtocol::CanPersist(Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SolverProtocol::CanRemember(Boolean,Boolean,Int32)Boolean",
        "DotNetProve.Core.SolverProtocol::InMemory(Boolean,Boolean)Boolean",
    },
    "CallerProofs::ModelRequest(Boolean,Boolean,SolverAnswer,Int32)Boolean": {
        "DotNetProve.Core.SolverProtocol::MissingModelAllowed(Boolean,Boolean,SolverAnswer)Boolean",
        "DotNetProve.Core.SolverProtocol::MissingWitness(Boolean,SolverAnswer,Int32)Boolean",
        "DotNetProve.Core.SolverProtocol::ReadModel(Boolean,SolverAnswer,Boolean)Boolean",
    },
    "CallerProofs::ModelContinuation(String,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SolverProtocol::ModelLine(String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SolverProtocol::ProtocolError(Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SolverRules::ParseAnswer(String)SolverAnswer",
    },
    "CallerProofs::ModelBoundary(Int32,Char,Int32,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::ModelStep(Int32,Char,Int32,Int32)Int32",
    },
    "CallerProofs::SolverExit(Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
        "DotNetProve.Core.SolverRules::CleanExit(Int32,Boolean,Boolean)Boolean",
    },
    "CallerProofs::SmallInterval(Int32,Int32)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.QueryRules::Magnitude(UInt64,Int32)UInt64",
        "DotNetProve.Core.QueryRules::NegativeBound(Int32,Int32)UInt64",
    },
    "CallerProofs::MethodOperands(UInt16)Boolean": {
        "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.InstructionEffects::CallSite(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::MethodPointer(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ReferencesMethod(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Operand(UInt16)Int32",
    },
    "CallerProofs::StatementResult(Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.BlockRules::Statement(Int32,Boolean,Boolean)Boolean",
        "DotNetProve.Core.IlRules::CallPushes(Boolean,Int32)Int32",
        "DotNetProve.Core.InstructionEffects::CallSite(Int32)Boolean",
    },
    "CallerProofs::FieldAccess(Int32)Boolean": {
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.InstructionEffects::FieldMutation(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::InstanceField(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::InteriorAddress(Int32)Boolean",
    },
    "CallerProofs::CaptureReceiver(Int32)Boolean": {
        "DotNetProve.Core.IlRules::ConsumesReceiver(Int32)Boolean",
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.InstructionEffects::InstanceField(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::RecoversCapture(Int32)Boolean",
    },
    "CallerProofs::ClauseMemory(UInt16)Boolean": {
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.IlRules::StoreBytes(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionEffects::ChangesArgument(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ContractWrite(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::InstanceField(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ReadsThroughPointer(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::SlotAddress(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean",
    },
    "CallerProofs::ClauseExit(Int32)Boolean": {
        "DotNetProve.Core.IlRules::DirectBranch(Int32)Boolean",
        "DotNetProve.Core.IlRules::FallsThrough(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::DroppedOrThrown(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::FinallyTransfer(Int32)Boolean",
    },
    "CallerProofs::ComparerAccess(UInt16)Boolean": {
        "DotNetProve.Core.InstructionEffects::ChangesArgument(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::MayUseComparer(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::SlotAddress(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Argument(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean",
    },
    "CallerProofs::ReadOnlyExpression(Int32)Boolean": {
        "DotNetProve.Core.IlRules::AnnotationInstruction(Int32)Boolean",
        "DotNetProve.Core.IlRules::OldValueInstruction(Int32)Boolean",
        "DotNetProve.Core.IlRules::PredicateInstruction(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ContractWrite(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::DroppedOrThrown(Int32)Boolean",
    },
    "CallerProofs::FoldOperations(Int32)Boolean": {
        "DotNetProve.Core.IlRules::CheckedArithmetic(Int32)Boolean",
        "DotNetProve.Core.IlRules::InductionInstruction(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ChangesArgument(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::FoldControl(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::SlotAddress(Int32)Boolean",
    },
    "CallerProofs::AwaitSlots(UInt16,UInt16,Int32)Boolean": {
        "DotNetProve.Core.InstructionEffects::AsyncSetup(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::AwaitSpill(Int32,Boolean,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Argument(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::ImplicitInt(Int32)Int32",
        "DotNetProve.Core.InstructionStream::Local(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::LocalAction(UInt16)Int32",
    },
    "CallerProofs::AwaitAddresses(UInt16,UInt16,Int32,Boolean)Boolean": {
        "DotNetProve.Core.InstructionEffects::SlotAddress(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Argument(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::Local(UInt16,Int32)Int32",
        "DotNetProve.Core.ScheduleSteps::AwaiterAddress(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ScheduleSteps::SpillTarget(Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::HistorySignature(Int32,Boolean,Int32,Boolean,Boolean,Boolean,Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::Predicate(Boolean,Int32,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::AttributeShape(Int32,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::Spec(Boolean,Int32,Int32,Boolean,Int32)Boolean",
    },
    "CallerProofs::HistoryMethods(Boolean,Int32,Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.MachineRules::CandidateTransition(Boolean,Int32,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::Initializer(Boolean,Int32,Int32,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::Transition(Boolean,Int32,Int32,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistoryContracts(Boolean,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::CompatibleContracts(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistoryRecord(Boolean,Boolean,Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.MachineRules::ImmutableRecord(Boolean,Boolean,Int32,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::NeedsMembership(Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistorySlice(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.HistoryChecks::FieldAllowed(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.HistoryChecks::FieldEnd(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.HistoryChecks::FieldLow(Int32,Int32)Int32",
        "DotNetProve.Core.HistoryChecks::RecordWidth(Int32)Int32",
    },
    "CallerProofs::HistoryMember(UInt64,Int32)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.HistoryChecks::Member(UInt64,Int32)UInt64",
        "DotNetProve.Core.ConstantEvaluator::Normalize(UInt64,Int32)UInt64",
    },
    "CallerProofs::HistoryInitial(String,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::Successor(String)Int32",
        "DotNetProve.Core.HistoryChecks::ValidInitial(Boolean,String,Boolean)Boolean",
    },
    "CallerProofs::HistoryWitness(Int32,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::IncludeCommand(WitnessPart)Boolean",
        "DotNetProve.Core.HistoryChecks::TransitionChecks(Int32,Int32)Int32",
        "DotNetProve.Core.MachineRules::WitnessKind(Int32,Int32,Int32,Boolean)WitnessPart",
    },
    "CallerProofs::HistoryObserved(UInt64,UInt64,Boolean,Boolean,UInt64,UInt64,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.MachineRules::MatchesCommand(UInt64,UInt64,Boolean,Boolean,UInt64,UInt64)Boolean",
        "DotNetProve.Core.MachineRules::SeenAfter(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistoryPath(Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.MachineRules::RelevantPath(Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistoryCover(String,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::SourceCover(Boolean,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::CheckPartition(String,Boolean)Boolean",
        "DotNetProve.Core.MachineRules::FinalCover(Boolean,Boolean)Boolean",
    },
    "CallerProofs::HistoryRefinement(Int32,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.HistoryChecks::CanRefine(Int32,Int32)Boolean",
        "DotNetProve.Core.HistoryChecks::RefinementProgress(Boolean,Boolean)Boolean",
    },
    "CallerProofs::ContractStatement(String,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.BlockRules::Ends(String)Boolean",
        "DotNetProve.Core.BlockRules::Entry(String)Boolean",
        "DotNetProve.Core.BlockRules::Statement(Int32,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ContractReturn(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::TailCandidate(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::ReturnsToContract(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ClauseJump(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::CrossesClause(Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ClauseLocal(UInt16,Boolean,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::LocalAccess(Int32,Boolean)Int32",
        "DotNetProve.Core.ControlFlow::EscapesClause(Int32,Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.IlOperands::StoresLocal(Int32)Boolean",
    },
    "CallerProofs::OperandDepth(Int64,Int32,Int32)Boolean": {
        "DotNetProve.Core.ControlFlow::PreviousDepth(Int64,Int32,Int32)Int64",
    },
    "CallerProofs::OldValueEdges(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::BranchInOperand(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::SkipsEvaluation(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ResumeClause(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Resume(Int32,Int32)Int32",
    },
    "CallerProofs::LoopCut(Int32,Int32,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Cut(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.BlockRules::RangeEntry(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::SeparateTest(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::NestedBody(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::OverlapsParent(Int32,Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::LoopEntry(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ControlFlow::BypassesTest(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::EntersLoop(Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::AnnotationEdge(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::CrossesAnnotation(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::SkipsEvaluation(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::LoopClosure(Int32,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ControlFlow::ExtraBackEdge(Int32,Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::LoopBackEdge(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::TestWindow(Int32,Int32,Int32,Int32,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::BranchKind(Int32)Int32",
        "DotNetProve.Core.BlockRules::LocalSlot(Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::TestEdge(Int32,Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::Window(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::TestLocal(Int32,Int32,Int32,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.ControlFlow::ObservesTestLocal(Int32,Int32,Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::PredicateWindow(Int32,Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::CacheWindow(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.BlockRules::Window(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ScanEdge(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::BranchKind(Int32)Int32",
        "DotNetProve.Core.ControlFlow::ScanBackEdge(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ScanContinuation(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.BlockRules::Inside(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.ControlFlow::InvalidContinuation(Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::ScanStore(Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ControlFlow::OverwritesScan(Int32,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::BranchOperands(Int32)Boolean": {
        "DotNetProve.Core.BlockRules::BranchKind(Int32)Int32",
        "DotNetProve.Core.BlockRules::BranchTest(Int32)String",
        "DotNetProve.Core.ExecutionRules::ComparisonKind(String)Int32",
    },
    "CallerProofs::OriginSlots(Int32,Int32)Boolean": {
        "DotNetProve.Core.OwnershipRules::OriginBit(Int32)UInt64",
        "DotNetProve.Core.OwnershipRules::SingleRoot(UInt64)Boolean",
    },
    "CallerProofs::ExclusiveTransfer(UInt64,UInt64,UInt64,Boolean)Boolean": {
        "DotNetProve.Core.OwnershipRules::CanTakeExclusive(UInt64,UInt64,Boolean)Boolean",
    },
    "CallerProofs::AttachField(UInt64,UInt64,Boolean)Boolean": {
        "DotNetProve.Core.OwnershipRules::CanAttach(UInt64,UInt64,Boolean)Boolean",
    },
    "CallerProofs::EndViews(UInt64,UInt64)Boolean": {
        "DotNetProve.Core.OwnershipRules::AfterOwnerUse(UInt64,UInt64,Boolean)UInt64",
        "DotNetProve.Core.OwnershipRules::AfterStorageChange(UInt64,UInt64)UInt64",
        "DotNetProve.Core.OwnershipRules::EndLoan(UInt64,UInt64)UInt64",
    },
    "CallerProofs::SpanSources(UInt64,UInt64,Boolean)Boolean": {
        "DotNetProve.Core.OwnershipRules::MatchesSpan(UInt64,UInt64,Boolean)Boolean",
        "DotNetProve.Core.OwnershipRules::WithinBorrowSources(UInt64,UInt64)Boolean",
    },
    "CallerProofs::RemovedOwnership(UInt64,UInt64,Boolean)Boolean": {
        "DotNetProve.Core.OwnershipRules::RemovedElement(UInt64,UInt64,Boolean)UInt64",
        "DotNetProve.Core.OwnershipRules::SharedProjection(UInt64)UInt64",
    },
    "CallerProofs::FieldJoin(Int32,Int32)Boolean": {
        "DotNetProve.Core.OwnershipRules::JoinFieldFacts(Int32,Int32)Int32",
    },
    "CallerProofs::ReturnedTable(Int32,Int32)Boolean": {
        "DotNetProve.Core.OwnershipRules::MeetTableFacts(Int32,Int32,Boolean)Int32",
    },
    "CallerProofs::SliceOverlap(Int32,Int32,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.OwnershipRules::DisjointRanges(Int32,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.OwnershipRules::SliceStart(Int32,Int32)Int32",
    },
    "CallerProofs::IterationLoan(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.OwnershipRules::LeavesIteration(Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::AndValue(Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::FoldAnd(Boolean,Boolean,Boolean,Boolean)BooleanFold",
    },
    "CallerProofs::OrValue(Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::FoldOr(Boolean,Boolean,Boolean,Boolean)BooleanFold",
    },
    "CallerProofs::JoinedViews(IntegerView,IntegerView,IntegerView)Boolean": {
        "DotNetProve.Core.OverflowMath::Views(IntegerView,IntegerView,IntegerView)IntegerView",
        "DotNetProve.Core.SymbolicRules::JoinViews(IntegerView,IntegerView)IntegerView",
    },
    "CallerProofs::StringIdentity(Boolean,Boolean,Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::JoinStringIds(Boolean,Boolean,Int32,Int32,Boolean)Boolean",
    },
    "CallerProofs::ObjectIdentity(Boolean,Boolean,Boolean,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.SymbolicRules::JoinObjectIds(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::IdentityComparison(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::CompareById(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ScalarReuse(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::ReuseScalar(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ScalarOperands(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ExecutionRules::ScalarComparison(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SymbolicRules::ReuseScalar(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::LocationComparison(Int32,Int32,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::ComparableLocations(Int32,Int32,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SymbolicRules::LogicalOrdering(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::PointerOperands(String,Boolean,Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.SymbolicRules::PointerArithmetic(String,Boolean,Boolean,Int32,Int32,Boolean)PointerOp",
    },
    "CallerProofs::OffsetRoundTrip(UInt64,UInt64,Int32)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.WordOperations::AddOrSubtract(UInt64,UInt64,Boolean)UInt64",
        "DotNetProve.Core.WordOperations::WrapOffset(UInt64,Int32)UInt64",
    },
    "CallerProofs::ConversionPlan(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.SymbolicRules::CheckTruncation(Boolean,Boolean,Int32,Int32)Boolean",
        "DotNetProve.Core.SymbolicRules::NarrowPlan(Int32,Int32,Int32)Narrowing",
    },
    "CallerProofs::WordResize(UInt64,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.ConstantBits::ResizeWord(UInt64,Int32,Int32,Boolean)UInt64",
        "DotNetProve.Core.SymbolicRules::CanResizeWord(Int32,Int32)Boolean",
    },
    "CallerProofs::SwitchTable(Int32,UInt32,Int32)Boolean": {
        "DotNetProve.Core.InstructionStream::Next(Int32,UInt16,UInt32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::TableEnd(Int32,UInt32,Int32)Int32",
    },
    "CallerProofs::OperandSpan(UInt16,Int32,Int32)Boolean": {
        "DotNetProve.Core.DecodeRules::FixedEnd(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
        "DotNetProve.Core.InstructionStream::Next(Int32,UInt16,UInt32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::Operand(UInt16)Int32",
    },
    "CallerProofs::MethodEnd(Int32,UInt16)Boolean": {
        "DotNetProve.Core.IlOperands::FallsOffEnd(Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.IlRules::FallsThrough(Int32)Boolean",
        "DotNetProve.Core.IlRules::Prefix(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::MissingEnd(Int32,Boolean)Boolean",
    },
    "CallerProofs::LoopJump(UInt16,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.IlRules::DirectBranch(Int32)Boolean",
        "DotNetProve.Core.InstructionSemantics::ShortBranch(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Jump(Int32,Int32,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::Target(Int32,Int32,Int32)Int32",
    },
    "CallerProofs::FoldEdge(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.InstructionStream::FoldTarget(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::Target(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::ValidTarget(Int32,Int32)Boolean",
    },
    "CallerProofs::LoopLocal(UInt16,Int32)Boolean": {
        "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
        "DotNetProve.Core.InstructionEffects::SlotAddress(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Local(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::LocalAction(UInt16)Int32",
        "DotNetProve.Core.InstructionStream::LocalBytes(Int32)Int32",
        "DotNetProve.Core.InstructionStream::Operand(UInt16)Int32",
    },
    "CallerProofs::LoopArgument(UInt16,Int32)Boolean": {
        "DotNetProve.Core.IlRules::PlainLoad(Int32)Boolean",
        "DotNetProve.Core.InstructionEffects::ChangesArgument(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::Argument(UInt16,Int32)Int32",
        "DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean",
    },
    "CallerProofs::DeclaredSlot(UInt16,UInt16,Int32,Int32)Boolean": {
        "DotNetProve.Core.IlOperands::InvalidArgument(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.IlOperands::InvalidLocal(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.IlOperands::ArgumentIndex(Int32,Int32)Int32",
        "DotNetProve.Core.IlOperands::LocalIndex(Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::BadSlot(UInt16,UInt16,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean",
    },
    "CallerProofs::ParameterSlot(Boolean,Boolean,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.IlOperands::SignatureMatches(Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.ExecutionRules::ParameterIndex(Int32,Boolean,Int32)Int32",
        "DotNetProve.Core.InstructionStream::ArgumentCount(Int32,Boolean)Int32",
    },
    "CallerProofs::CallInputs(Int32,Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ExecutionRules::ReceiverIndex(Int32,Int32)Int32",
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.InstructionEffects::CallSite(Int32)Boolean",
        "DotNetProve.Core.InstructionStream::ArgumentWindow(Int32,Boolean,Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::Receiver(Int32,Int32,Int32)Int32",
    },
    "CallerProofs::StackReceiver(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.ExecutionRules::ReceiverIndex(Int32,Int32)Int32",
        "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
        "DotNetProve.Core.InstructionStream::Receiver(Int32,Int32,Int32)Int32",
    },
    "CallerProofs::MutationLiteral(Int32,Int32)Boolean": {
        "DotNetProve.Core.InstructionEffects::IntegerLiteral(Int32,Int32)Int32",
        "DotNetProve.Core.InstructionStream::ImplicitInt(Int32)Int32",
    },
    "CallerProofs::DecimalSource(String,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.NumericCalls::ConvertDecimal(Boolean,Boolean,String,String)Boolean",
        "DotNetProve.Core.NumericCalls::DecimalBits(String)Int32",
        "DotNetProve.Core.NumericCalls::DecimalInput(String)Int32",
        "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
        "DotNetProve.Core.PrimitiveRules::Signed(String)Boolean",
    },
    "CallerProofs::IntegerEndpoints(String)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.NumericCalls::DecimalBits(String)Int32",
        "DotNetProve.Core.NumericCalls::DecimalMaximum(String)UInt64",
        "DotNetProve.Core.NumericCalls::FloatLimit(Int32,Boolean,Boolean)UInt64",
        "DotNetProve.Core.PrimitiveRules::Signed(String)Boolean",
    },
    "CallerProofs::FloatCastRange(Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.IntegerConversions::Maximum(Int32,Boolean)UInt64",
        "DotNetProve.Core.NumericCalls::ConversionWidth(Int32,Boolean)Int32",
        "DotNetProve.Core.NumericCalls::FloatLimit(Int32,Boolean,Boolean)UInt64",
    },
    "CallerProofs::RoundDigits(String,Boolean,String,UInt64)Boolean": {
        "DotNetProve.Core.NumericCalls::RoundOverload(String,Boolean,String)Boolean",
        "DotNetProve.Core.NumericModel::DecimalPower(UInt64)Int32",
    },
    "CallerProofs::WitnessScale(UInt32)Boolean": {
        "DotNetProve.Core.NumericModel::DecimalPower(UInt64)Int32",
        "DotNetProve.Core.NumericModel::PackedPower(UInt32)Int32",
    },
    "CallerProofs::AbsoluteMagnitude(String,String,Int64)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.NumericModel::SignMask(Int32)UInt64",
        "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
        "DotNetProve.Core.ScalarLayout::AbsoluteInteger(String,String)Boolean",
    },
    "CallerProofs::MathOperands(String,String,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.NumericCalls::Arguments(Int32,Boolean,Boolean)Boolean",
        "DotNetProve.Core.NumericCalls::MathTarget(String,String)String",
        "DotNetProve.Core.NumericCalls::NumericType(String)Boolean",
    },
    "CallerProofs::NumericPredicates(String,String,Boolean,Boolean,Boolean,Boolean,String)Boolean": {
        "DotNetProve.Core.FloatRules::PredicateName(String)Boolean",
        "DotNetProve.Core.NumericCalls::DecimalTest(Boolean,String,Boolean,Boolean,String)Boolean",
        "DotNetProve.Core.NumericCalls::FloatTest(Boolean,String,Boolean,String)Boolean",
        "DotNetProve.Core.ScalarLayout::DecimalOperator(String)Boolean",
    },
    "CallerProofs::FloatOperands(String,String)Boolean": {
        "DotNetProve.Core.FloatRules::ValidOperands(Boolean,Int32,Boolean,Boolean,Int32)Boolean",
        "DotNetProve.Core.NumericCalls::FloatWidth(String)Int32",
        "DotNetProve.Core.NumericCalls::Promote(Int32)Int32",
    },
    "CallerProofs::HalfConversion(String,Boolean)Boolean": {
        "DotNetProve.Core.FloatRules::ConversionOpcode(Boolean,Boolean)String",
        "DotNetProve.Core.FloatRules::ConversionOperator(String)Boolean",
    },
    "CallerProofs::FloatSign(Int32,UInt64)Boolean": {
        "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
        "DotNetProve.Core.NumericCalls::FloatMask(Int32,Boolean)UInt64",
        "DotNetProve.Core.NumericModel::QuietNaNMask(Int32)UInt64",
    },
    "CallerProofs::BinaryDispatch(String)Boolean": {
        "DotNetProve.Core.ScalarLayout::OrderOperator(String)String",
        "DotNetProve.Core.NumericCalls::Arithmetic(String)Boolean",
        "DotNetProve.Core.NumericCalls::FloatBinary(String)String",
        "DotNetProve.Core.NumericModel::DecimalDivisor(String)Boolean",
    },
    "CallerProofs::UnorderedPair(Boolean,Boolean)Boolean": {
        "DotNetProve.Core.NumericCalls::NegateRelation(String,String)Boolean",
        "DotNetProve.Core.NumericModel::FloatRelation(String)String",
    },
    "CallerProofs::IntegerSlot(String,Int32)Boolean": {
        "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
        "DotNetProve.Core.PrimitiveRules::Scalar(String)Boolean",
        "DotNetProve.Core.ScalarLayout::IntegerBits(String,Boolean,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::Native(String,Boolean)Boolean",
        "DotNetProve.Core.ScalarLayout::Size(String,Boolean,Boolean,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
    },
    "CallerProofs::IntegerLoad(Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ScalarLayout::LoadBits(Int32,Int32)Int32",
        "DotNetProve.Core.IlRules::SignedLoad(Int32)Boolean",
        "DotNetProve.Core.IlRules::TypedLoad(Int32)Boolean",
        "DotNetProve.Core.OverflowMath::StackView(Int32,Int32,Boolean)IntegerView",
        "DotNetProve.Core.ScalarLayout::LoadWidth(Int32,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
    },
    "CallerProofs::StoreFootprint(Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ScalarLayout::LoadBits(Int32,Int32)Int32",
        "DotNetProve.Core.IlRules::StoreBytes(Int32,Int32,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::LoadWidth(Int32,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
    },
    "CallerProofs::StoreEvidence(Boolean,Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.OverflowMath::StoreView(Boolean,Int32,Boolean)IntegerView",
        "DotNetProve.Core.ScalarLayout::CompatibleStore(Boolean,Boolean,Int32,Int32)Boolean",
        "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
        "DotNetProve.Core.ScalarLayout::ViewOf(Boolean)IntegerView",
    },
    "CallerProofs::ArithmeticChecks(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OverflowMath::ArithmeticViews(Boolean,IntegerView,Boolean,IntegerView,Boolean,IntegerView)IntegerView",
        "DotNetProve.Core.ScalarLayout::ViewOf(Boolean)IntegerView",
    },
    "CallerProofs::CheckedCastPair(Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.IntegerConversions::CheckedUnsignedSource(Int32)Boolean",
        "DotNetProve.Core.IntegerConversions::SignedTarget(Int32)Boolean",
        "DotNetProve.Core.IntegerConversions::StackBits(Int32,Int32)Int32",
        "DotNetProve.Core.IntegerConversions::TargetBits(Int32,Int32)Int32",
        "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
    },
    "CallerProofs::ComparisonWidth(Int32,Int32)Boolean": {
        "DotNetProve.Core.OverflowMath::ComparisonBits(Int32,Int32)Int32",
    },
    "CallerProofs::NarrowingCheck(Boolean,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.IntegerConversions::StackBits(Int32,Int32)Int32",
        "DotNetProve.Core.IntegerConversions::TargetBits(Int32,Int32)Int32",
        "DotNetProve.Core.SymbolicRules::CheckTruncation(Boolean,Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::RecordStorage(Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
        "DotNetProve.Core.StorageLayout::RowBytes(Int32,Boolean)Int32",
        "DotNetProve.Core.StorageLayout::SequenceStride(Int32,Char,Int32)Int32",
    },
    "CallerProofs::PackedRows(Boolean,Int32,Boolean,Int32,Boolean)Boolean": {
        "DotNetProve.Core.NumericModel::PackedArray(Boolean,Int32,Boolean,Int32,Boolean)Boolean",
        "DotNetProve.Core.StorageLayout::ArrayCopyElement(Boolean,Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::ArrayCapacity(Int32,Boolean,Int32,Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.StorageLayout::ArrayLimit(Int32,Boolean,UInt64,Int32)UInt64",
        "DotNetProve.Core.StorageLayout::SequenceStride(Int32,Char,Int32)Int32",
    },
    "CallerProofs::ReferenceGrowth(Int32,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.StorageLayout::InputGrowthLimit(Int32,Boolean,Int32,UInt64)UInt64",
        "DotNetProve.Core.StorageLayout::SequenceStride(Int32,Char,Int32)Int32",
    },
    "CallerProofs::ArrayTracking(Int32,Boolean,Boolean,UInt64)Boolean": {
        "DotNetProve.Core.StorageLayout::SharedEmpty(Boolean,Boolean,UInt64)Boolean",
        "DotNetProve.Core.StorageLayout::TrackAllocation(Int32,Boolean)Boolean",
    },
    "CallerProofs::LiveRead(Int32,Boolean,Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.StorageLayout::LaterAllocation(Int32,Int32,Boolean)Boolean",
        "DotNetProve.Core.StorageLayout::TrackUse(Int32,Boolean,Boolean)Boolean",
    },
    "CallerProofs::ScalarCopy(Int32,Int32,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.StorageLayout::ArrayCopyElement(Boolean,Boolean,Int32,Int32)Boolean",
        "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
        "DotNetProve.Core.StorageLayout::SequenceStride(Int32,Char,Int32)Int32",
    },
    "CallerProofs::IntegerInitializer(Byte,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.InitializerRules::IntegerBytes(Byte,Int32)Int32",
        "DotNetProve.Core.StorageLayout::CopyFits(UInt64,Int32,Int32)Boolean",
    },
    "CallerProofs::BlobInitializer(Int32,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.InitializerRules::DataField(Int32,Boolean)Boolean",
        "DotNetProve.Core.InitializerRules::PackedSize(Int32,Int32)Int32",
        "DotNetProve.Core.StorageLayout::CopyFits(UInt64,Int32,Int32)Boolean",
    },
    "CallerProofs::LiteralUnit(Char)Boolean": {
        "DotNetProve.Core.TextMemory::Decode(Byte,Byte)Char",
        "DotNetProve.Core.TextMemory::Octet(Char,Boolean)Byte",
    },
    "CallerProofs::LiteralPosition(Int32,Int32)Boolean": {
        "DotNetProve.Core.TextMemory::Bytes(Int32)UInt64",
        "DotNetProve.Core.TextMemory::Offset(Int32,Boolean)UInt32",
    },
    "CallerProofs::WitnessPrefix(Int32,Int32)Boolean": {
        "DotNetProve.Core.TextMemory::Prefix(Int32,Int32)Int32",
    },
    "CallerProofs::ConstructedStringBytes(UInt64)Boolean": {
        "DotNetProve.Core.TextMemory::Offset(Int32,Boolean)UInt32",
        "DotNetProve.Core.TextMemory::StoredBytes(UInt64)UInt64",
    },
    "CallerProofs::CharSpanPreview(Int32)Boolean": {
        "DotNetProve.Core.TextMemory::DisplayBytes(Int32,Int32)Int64",
        "DotNetProve.Core.TextMemory::Prefix(Int32,Int32)Int32",
    },
    "CallerProofs::LiteralHandle(Int32)Boolean": {
        "DotNetProve.Core.TextMemory::UserString(Int32)Int32",
    },
    "CallerProofs::RecursiveEvidence(String,Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.ProofRules::BlocksCaller(Int32,Int32,String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::ChangedDependencies(String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::VerifiedAt(Int32,Int32,String)Boolean",
    },
    "CallerProofs::CaseBounds(Int32,Int32)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Bound(Int32,Boolean,Int32)Int32",
    },
    "CallerProofs::InferenceMode(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,String,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.ProofRules::CanInfer(Boolean,String,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::Explain(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::Infer(Boolean,Boolean,Boolean,Boolean)Boolean",
    },
    "CallerProofs::InferencePaths(Int32,Boolean,Int32,Int32,Int32,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.SuggestionRules::Eligible(Int32,Boolean,Int32,Int32)Boolean",
        "DotNetProve.Core.SuggestionRules::SimpleTheory(Int32,Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::ResultExpression(String,Boolean,Boolean,String)Boolean": {
        "DotNetProve.Core.SuggestionRules::CanPost(Boolean,String)Boolean",
        "DotNetProve.Core.SuggestionRules::Reserved(String,Boolean)Boolean",
    },
    "CallerProofs::LengthGuard(Int64)Boolean": {
        "DotNetProve.Core.SuggestionRules::LengthThreshold(Int64)Boolean",
        "DotNetProve.Core.SuggestionRules::SignedConstant(Int64,Int32)Boolean",
    },
    "CallerProofs::WidenedExpression(String,Boolean,Boolean,Int32)Boolean": {
        "DotNetProve.Core.SuggestionRules::ArithmeticSymbol(String)String",
        "DotNetProve.Core.SuggestionRules::WideGuard(Boolean,Boolean,Int32)Boolean",
    },
    "CallerProofs::MinimizedGuard(Int32,Int32,Boolean,Boolean,String,String)Boolean": {
        "DotNetProve.Core.SuggestionRules::GuardSet(Int32,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SuggestionRules::ValidDomain(String,String)Boolean",
    },
    "CallerProofs::CandidateAnswers(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.SuggestionRules::PostIndex(Int32,Int32)Int32",
    },
    "CallerProofs::GuardCaller(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,String,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.SuggestionRules::ExcludedCaller(Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SuggestionRules::Verified(String,Int32,Int32,Int32)Boolean",
        "DotNetProve.Core.SuggestionRules::WithholdGuard(Boolean,Boolean,Boolean,Int32,Boolean)Boolean",
    },
    "CallerProofs::FinalWidth(Boolean,Boolean,Boolean,Int32,Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.SuggestionRules::NeedsHints(Boolean,Int32,Int32,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.SuggestionRules::SameSuggestion(Boolean,Int32,Int32,Boolean)Boolean",
    },
    "CallerProofs::SuggestionReport(Boolean,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.SuggestionRules::Change(Int32,Boolean)Boolean",
        "DotNetProve.Core.SuggestionRules::ReportMethod(Boolean,Int32,Int32)Boolean",
    },
    "CallerProofs::RunOutcome(Int32,Boolean,Int32,Boolean,Int32)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Missing(Int32,Boolean,Int32,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::Success(Boolean,Int32)Boolean",
    },
    "CallerProofs::FailureExpectation(Boolean,Boolean,Boolean,Boolean,Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Expected(Boolean,Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::ReasonMatches(Int32,Boolean)Boolean",
    },
    "CallerProofs::ObligationOutcome(Int32,Boolean,Boolean,Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Inconclusive(Int32,Boolean,Boolean)DotNetProve.Core.OutcomePolicy/Resolution",
        "DotNetProve.Core.OutcomePolicy::UncertainComparison(Boolean,Int32,Int32,Int32)Boolean",
    },
    "CallerProofs::UnconditionalPolicy(String,Int32,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::NeedsUnconditional(Boolean,Boolean,Boolean,Boolean)Boolean",
        "DotNetProve.Core.OutcomePolicy::Status(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)String",
    },
    "CallerProofs::ReportedOutcome(String,Int32,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::Status(Boolean,Boolean,Boolean,Boolean,Boolean,Boolean,Boolean)String",
        "DotNetProve.Core.OutcomePolicy::EditorProof(Int32,Boolean,Boolean,String)Boolean",
    },
    "CallerProofs::DependencyEvidence(Int32,Int32,String,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.OutcomePolicy::VerifiedAt(Int32,Int32,String)Boolean",
        "DotNetProve.Core.ProofRules::BlocksCaller(Int32,Int32,String,Boolean,Boolean)Boolean",
    },
    "CallerProofs::KnownOperation(String)Boolean": {"DotNetProve.Core.WorkerRules::AtomicOperation(String)String"},
    "CallerProofs::KnownWitnessPart(Int32,Int32,Int32,Boolean)Boolean":
        {"DotNetProve.Core.MachineRules::WitnessKind(Int32,Int32,Int32,Boolean)WitnessPart"},
    "CallerProofs::KnownReachability(String)Boolean": {"DotNetProve.Core.SolverProtocol::Coverage(String)Reachability"},
    "CallerProofs::BatchDisposition(Int32,Int32,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
    },
    "CallerProofs::CacheEvidence(String,String,Int32,Int32,Boolean)Boolean": {
        "DotNetProve.Core.QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
        "DotNetProve.Core.QueryPlan::Match(String,SolverAnswer)Boolean",
        "DotNetProve.Core.QueryPlan::TryMemory(String,Boolean)Boolean",
        "DotNetProve.Core.SolverRules::CacheMatch(SolverAnswer,SolverAnswer)Boolean",
        "DotNetProve.Core.SolverRules::ParseAnswer(String)SolverAnswer",
    },
    "CallerProofs::CacheLookup(Boolean,Boolean,Int32,Int32)Boolean": {
        "DotNetProve.Core.QueryPlan::Reuse(Boolean,Boolean,Int32,Int32)Int32",
    },
    "CallerProofs::ObligationRetry(String,Int32,Int32)Boolean": {
        "DotNetProve.Core.SolverProtocol::QuantifiedSeconds(Int32,Int32)Int32",
        "DotNetProve.Core.QueryPlan::RetryBudget(String,Int32,Int32)Int32",
        "DotNetProve.Core.SolverTimeout::Milliseconds(Int32)Int32",
    },
    "CallerProofs::CoverageRetry(String,Int32,Boolean,Boolean)Boolean": {
        "DotNetProve.Core.QueryPlan::CoverageBudget(Int32,Boolean,Boolean)Int32",
        "DotNetProve.Core.QueryPlan::RetryBudget(String,Int32,Int32)Int32",
    },
    "CallerProofs::StoreByteFits(Int32,Int32,Int32)Boolean": {
        "DotNetProve.Core.NumericModel::StoreWidth(Int32,Int32)Int32",
        "DotNetProve.Core.ByteRanges::ByteLow(Int32)Int32",
        "DotNetProve.Core.ByteRanges::ByteHigh(Int32)Int32",
    },
    "CallerProofs::TimeStorage(String)Boolean": {
        "DotNetProve.Core.TimeRules::IsTimeType(String)Boolean",
    },
    "CallerProofs::TimeDispatch(String)Boolean": {
        "DotNetProve.Core.TimeRules::Comparison(String)String",
        "DotNetProve.Core.ScalarLayout::OrderOperator(String)String",
    },
    "CallerProofs::FrameworkFacade(String,String)Boolean": {
        "DotNetProve.Core.TypeNames::FrameworkReference(String,String)Boolean",
        "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
    },
    "CallerProofs::MethodKey(String,Int32)Boolean": {
        "DotNetProve.Core.TypeNames::Short(String)String",
    },
    "World::OpenTypeBoundary(String,Int32)Boolean": {
        "World::GenericArgsAt(String)Int32",
        "DotNetProve.Core.TypeNames::StartsName(Char)Boolean",
    },
    "World::TypeArgumentSlots(String)Boolean": {"World::SplitArgs(String)String[]"},
    "World::ArgumentBoundary(String,Int32)Boolean": {"World::ArgumentEnd(String,Int32)Int32"},
}
# Uncontracted reference functions are checked directly in their own
# assembly. Check all reports together for duplicates and missing widths.
checks = []
for path in sys.argv[1:]:
    with open(path, encoding="utf-8") as source:
        try:
            report = json.load(source)
        except json.JSONDecodeError as error:
            sys.exit(f"Invalid self-proof report ({error}): {error.doc[:2000]}")
    if report["error"]:
        sys.exit(f"Failed self-check: {report['error']}")
    if not report["expectationsMet"]:
        for check in report["checks"]:
            if not check["expectationMet"] or check["status"] != "proved":
                print(f"FAIL {check['signature']} (nint {check['width']}) "
                      f"{check['status']}: {check['message']}", file=sys.stderr)
        sys.exit("Failed self-check: unmet expectation")
    checks.extend(report["checks"])

# The checked active pattern is a production helper, with its own callers in F#.
core_dependencies = {
    f"DotNetProve.Core.EvidenceRules::{method}Boolean": {"DotNetProve.Core.EvidenceRules::|PositiveUpTo|_|(Int32,Int32)Boolean"}
    for method in ("SmallInputs(Boolean,Int32,Boolean,Int32)", "SimpleWord(Boolean,Boolean,Int32)")
}
core_dependencies["DotNetProve.Core.ByteRanges::Blob(Int32,Boolean,Int32,Int32,Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.InitializerRules::BlobLayout(Int32)Boolean",
}
core_dependencies["DotNetProve.Core.ByteRanges::ByteHigh(Int32)Int32"] = {
    "DotNetProve.Core.MachineRules::FieldHigh(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ByteRanges::ByteLow(Int32)Int32"] = {
    "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
    "DotNetProve.Core.ByteRanges::ByteHigh(Int32)Int32",
}
core_dependencies["DotNetProve.Core.ByteRanges::CanRead(Int32,Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.InitializerRules::FitsSection(Int32,Int32,Int32,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.ByteRanges::InBounds(UInt64,Int32,UInt64)Boolean"] = {
    "DotNetProve.Core.MemoryRanges::FitsRegion(UInt64,UInt64,UInt64)Boolean",
}
core_dependencies["DotNetProve.Core.ByteRanges::KnownBytes(UInt64,Int32)Int64"] = {
    "DotNetProve.Core.ByteRanges::FitsOffset(UInt64,Int32)Boolean",
    "DotNetProve.Core.ByteRanges::ScaledBytes(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ByteRanges::Middle(Int32,Int32)Int32"] = {
    "DotNetProve.Core.ByteRanges::RightHalf(Int32,Int32)Int32",
    "DotNetProve.Core.InitializerRules::Split(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ByteRanges::RightHalf(Int32,Int32)Int32"] = {
    "DotNetProve.Core.InitializerRules::Split(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ByteRanges::ScaledBytes(UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.ByteRanges::FitsOffset(UInt64,Int32)Boolean",
    "DotNetProve.Core.MemoryRanges::ByteOffset(UInt32,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ByteRanges::StaticData(Int32,Int32,Boolean)Boolean"] = {
    "DotNetProve.Core.InitializerRules::StaticStorage(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.ScalarLayout::AbsoluteInteger(String,String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.ScalarLayout::AcceptsDecimalArgument(Boolean,Boolean,String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.ScalarLayout::DecimalOperator(String)Boolean"] = {
    "DotNetProve.Core.ScalarLayout::OrderOperator(String)String",
}
core_dependencies["DotNetProve.Core.ScalarLayout::IntegerBits(String,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
    "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
}
core_dependencies["DotNetProve.Core.ScalarLayout::LoadStackBits(Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScalarLayout::LoadBits(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ScalarLayout::LoadWidth(Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScalarLayout::LoadBits(Int32,Int32)Int32",
    "DotNetProve.Core.ScalarLayout::LoadStackBits(Int32,Int32)Int32",
    "DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.ScalarLayout::Size(String,Boolean,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
    "DotNetProve.Core.PrimitiveRules::StorageBytes(Int32,Boolean,Boolean,Int32)Int32",
    "DotNetProve.Core.ScalarLayout::Native(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.ScalarLayout::StackBits(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.PrimitiveRules::IntegerStackWidth(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.ConstantBits::ArithmeticShiftRight(UInt64,UInt64,Int32)Int64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::CanFoldSignedDivision(UInt64,UInt64,Int32)Boolean"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::LogicalShiftRight(UInt64,UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::Mask(Int32)UInt64"] = {
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::ResizeWord(UInt64,Int32,Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::ShiftLeft(UInt64,UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantBits::SignedOrder(UInt64,UInt64,Int32)Int32"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantEvaluator::Normalize(UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantEvaluator::Shift(UInt64,UInt64,Int32,String)UInt64"] = {
    "DotNetProve.Core.ConstantBits::ArithmeticShiftRight(UInt64,UInt64,Int32)Int64",
    "DotNetProve.Core.ConstantBits::LogicalShiftRight(UInt64,UInt64,Int32)UInt64",
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::ShiftLeft(UInt64,UInt64,Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ConstantEvaluator::SignedComparison(String,UInt64,UInt64,Int32)Boolean"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignedOrder(UInt64,UInt64,Int32)Int32",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.WordOperations::Compare(String,UInt64,UInt64,Int32)Boolean"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignedOrder(UInt64,UInt64,Int32)Int32",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.ConstantEvaluator::SignedComparison(String,UInt64,UInt64,Int32)Boolean",
    "DotNetProve.Core.ConstantEvaluator::UnsignedComparison(String,UInt64,UInt64)Boolean",
    "DotNetProve.Core.ExecutionRules::ComparisonKind(String)Int32",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.WordOperations::DivideWords(UInt64,UInt64,Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::CanFoldSignedDivision(UInt64,UInt64,Int32)Boolean",
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.ConstantBits::SignExtend(UInt64,Int32)Int64",
    "DotNetProve.Core.ConstantEvaluator::SignedDivision(Int64,Int64,Boolean)UInt64",
    "DotNetProve.Core.WordShifts::Arithmetic(Int64,Int32)Int64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.WordOperations::WrapOffset(UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.ConstantEvaluator::Normalize(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.FloatRules::Format(Int32)String"] = {
    "DotNetProve.Core.NumericModel::FloatFormat(Int32)String",
}
core_dependencies["DotNetProve.Core.FloatRules::MagnitudeMask(Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.NumericModel::SignMask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.FloatRules::SaturationMinimum(Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.IntegerConversions::Minimum(Int32,Boolean)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.IntegerConversions::CheckedUnsignedSource(Int32)Boolean"] = {
    "DotNetProve.Core.IlRules::|Between|_|(System.Reflection.Metadata.ILOpCode,System.Reflection.Metadata.ILOpCode,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.IntegerConversions::Maximum(Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.IntegerConversions::Minimum(Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.IntegerConversions::SignedTarget(Int32)Boolean"] = {
    "DotNetProve.Core.IlRules::|Opcode|_|(System.Reflection.Metadata.ILOpCode,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.IntegerConversions::StackBits(Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlRules::|Opcode|_|(System.Reflection.Metadata.ILOpCode,Int32)Boolean",
    "DotNetProve.Core.IntegerConversions::TargetBits(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.IntegerConversions::TargetBits(Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlRules::|Opcode|_|(System.Reflection.Metadata.ILOpCode,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::Arithmetic(String)Boolean"] = {
    "DotNetProve.Core.NumericModel::FloatOperation(String)String",
}
core_dependencies["DotNetProve.Core.NumericCalls::ConversionWidth(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.FloatRules::CanConvertToInteger(Int32,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::ConvertDecimal(Boolean,Boolean,String,String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
    "DotNetProve.Core.ScalarLayout::AcceptsDecimalArgument(Boolean,Boolean,String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::DecimalBits(String)Int32"] = {
    "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
    "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
    "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
}
core_dependencies["DotNetProve.Core.NumericCalls::DecimalInput(String)Int32"] = {
    "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
    "DotNetProve.Core.PrimitiveRules::Signed(String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::DecimalMaximum(String)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.IntegerConversions::Maximum(Int32,Boolean)UInt64",
    "DotNetProve.Core.NumericCalls::DecimalBits(String)Int32",
    "DotNetProve.Core.PrimitiveRules::Signed(String)Boolean",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.NumericCalls::DecimalTest(Boolean,String,Boolean,Boolean,String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
    "DotNetProve.Core.ScalarLayout::DecimalOperator(String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::FloatBinary(String)String"] = {
    "DotNetProve.Core.FloatRules::ArithmeticOperator(String)String",
    "DotNetProve.Core.ScalarLayout::OrderOperator(String)String",
}
core_dependencies["DotNetProve.Core.NumericCalls::FloatLimit(Int32,Boolean,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.FloatRules::SaturationMinimum(Int32,Boolean)UInt64",
    "DotNetProve.Core.IntegerConversions::Maximum(Int32,Boolean)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.NumericCalls::FloatMask(Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.FloatRules::MagnitudeMask(Int32)UInt64",
    "DotNetProve.Core.NumericModel::SignMask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Left(UInt64,Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.NumericCalls::FloatTest(Boolean,String,Boolean,String)Boolean"] = {
    "DotNetProve.Core.FloatRules::PredicateName(String)Boolean",
    "DotNetProve.Core.FloatRules::PredicateSignature(Boolean,String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::FloatWidth(String)Int32"] = {
    "DotNetProve.Core.ByteRanges::Bits(Int32)Int32",
    "DotNetProve.Core.PrimitiveRules::FixedBytes(String)Int32",
}
core_dependencies["DotNetProve.Core.NumericCalls::MathTarget(String,String)String"] = {
    "DotNetProve.Core.ScalarLayout::SystemMath(String,String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::NegateRelation(String,String)Boolean"] = {
    "DotNetProve.Core.NumericModel::Unordered(String)Boolean",
}
core_dependencies["DotNetProve.Core.NumericCalls::Promote(Int32)Int32"] = {
    "DotNetProve.Core.FloatRules::ArithmeticWidth(Int32)Int32",
    "DotNetProve.Core.FloatRules::Format(Int32)String",
}
core_dependencies["DotNetProve.Core.NumericModel::QuietNaNMask(Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.NumericModel::SignMask(Int32)UInt64"] = {
    "DotNetProve.Core.ConstantBits::Mask(Int32)UInt64",
    "DotNetProve.Core.WordShifts::Right(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.ControlFlow::EndsClause(String)Boolean"] = {
    "DotNetProve.Core.ControlFlow::EntryClause(String)Boolean",
}
core_dependencies["DotNetProve.Core.ControlFlow::ForwardTarget(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ControlFlow::BranchTarget(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionEffects::IntegerLiteral(Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlRules::SmallConstant(Int32)Int32",
}
# These active patterns compare the original Int32 before any conversion
# to the narrower metadata enum. Keep the comparisons visible to the proof.
opcode = "DotNetProve.Core.IlRules::|Opcode|_|(System.Reflection.Metadata.ILOpCode,Int32)Boolean"
between = "DotNetProve.Core.IlRules::|Between|_|(System.Reflection.Metadata.ILOpCode,System.Reflection.Metadata.ILOpCode,Int32)Boolean"
for caller in (
    "BlockRules::RangeEntry(Int32,Int32,Int32,Int32)Boolean",
    "BlockRules::TailCandidate(Int32,Int32,Int32,Int32)Boolean",
    "BlockRules::TestEdge(Int32,Int32,Int32,Int32,Int32)Boolean",
    "ExecutionRules::KeepStackAddress(Int32,Boolean,Boolean,Boolean)Boolean",
    "ExecutionRules::TruthBranch(Int32)Boolean",
    "IlRules::CheckedArithmetic(Int32)Boolean",
    "ControlFlow::ScanBackEdge(Int32,Int32,Int32)Boolean",
    "IlRules::ConsumesReceiver(Int32)Boolean",
    "IlRules::FallsThrough(Int32)Boolean",
    "IlRules::Prefix(Int32)Boolean",
    "IlRules::SignedLoad(Int32)Boolean",
    "IlRules::TypedLoad(Int32)Boolean",
    "InstructionEffects::AsyncSetup(Int32,Int32,Int32)Boolean",
    "InstructionEffects::CallSite(Int32)Boolean",
    "InstructionEffects::ChangesArgument(Int32)Boolean",
    "InstructionEffects::DroppedOrThrown(Int32)Boolean",
    "InstructionEffects::FieldMutation(Int32)Boolean",
    "InstructionEffects::FinallyTransfer(Int32)Boolean",
    "InstructionEffects::FoldControl(Int32)Boolean",
    "InstructionEffects::InstanceField(Int32)Boolean",
    "InstructionEffects::IntegerLiteral(Int32,Int32)Int32",
    "InstructionEffects::InteriorAddress(Int32)Boolean",
    "InstructionEffects::MayUseComparer(Int32)Boolean",
    "InstructionEffects::MethodPointer(Int32)Boolean",
    "InstructionEffects::RecoversCapture(Int32)Boolean",
    "InstructionEffects::ReferencesMethod(Int32)Boolean",
    "InstructionEffects::SlotAddress(Int32)Boolean",
    "InstructionSemantics::CheckedOperator(Int32)String",
    "InstructionSemantics::CheckedSigned(Int32)Boolean",
    "InstructionSemantics::ComparisonOperator(Int32)String",
    "InstructionSemantics::DivisionChecks(Int32)Int32",
    "InstructionSemantics::NegatesTest(Int32)Boolean",
    "InstructionSemantics::ShiftOperator(Int32)String",
):
    core_dependencies.setdefault("DotNetProve.Core." + caller, set()).update({opcode})
for caller in (
    "DecodeRules::FixedOperandSize(Int32)Int32",
    "IlOperands::ArgumentLoad(Int32,Int32)Int32",
    "IlOperands::LoadsLocal(Int32)Boolean",
    "IlOperands::LocalIndex(Int32,Int32)Int32",
    "IlOperands::StoresLocal(Int32)Boolean",
    "IlRules::AnnotationInstruction(Int32)Boolean",
    "IlRules::DirectBranch(Int32)Boolean",
    "IlRules::InductionInstruction(Int32)Boolean",
    "IlRules::OldValueInstruction(Int32)Boolean",
    "IlRules::PlainLoad(Int32)Boolean",
    "IlRules::PredicateInstruction(Int32)Boolean",
    "IlRules::ReceiverDepth(Int32)Int32",
    "IlRules::WorkerInstruction(Int32)Boolean",
    "InstructionEffects::AwaitSpill(Int32,Boolean,Int32,Int32,Int32)Boolean",
    "InstructionEffects::ContractWrite(Int32)Boolean",
    "InstructionEffects::ReadsThroughPointer(Int32)Boolean",
    "InstructionSemantics::ShortBranch(Int32)Boolean",
):
    core_dependencies.setdefault("DotNetProve.Core." + caller, set()).update({opcode, between})
core_dependencies["DotNetProve.Core.BlockRules::BranchKind(Int32)Int32"] = {
    "DotNetProve.Core.ExecutionRules::TruthBranch(Int32)Boolean",
    "DotNetProve.Core.InstructionSemantics::NegatesTest(Int32)Boolean",
}
core_dependencies["DotNetProve.Core.BlockRules::BranchTest(Int32)String"] = {
    "DotNetProve.Core.BlockRules::BranchKind(Int32)Int32",
    "DotNetProve.Core.ExecutionRules::ComparisonKind(String)Int32",
    "DotNetProve.Core.InstructionSemantics::BranchOperator(Int32)String",
}
core_dependencies["DotNetProve.Core.BlockRules::Ends(String)Boolean"] = {
    "DotNetProve.Core.BlockRules::Entry(String)Boolean",
    "DotNetProve.Core.ControlFlow::EndsClause(String)Boolean",
}
core_dependencies["DotNetProve.Core.BlockRules::Entry(String)Boolean"] = {
    "DotNetProve.Core.ControlFlow::EntryClause(String)Boolean",
}
core_dependencies["DotNetProve.Core.BlockRules::LocalAccess(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.IlOperands::StoresLocal(Int32)Boolean",
}
core_dependencies["DotNetProve.Core.BlockRules::Statement(Int32,Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.ControlFlow::CallStatement(Boolean,Boolean,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.DecodeRules::FixedEnd(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
    "DotNetProve.Core.IlOperands::InstructionEnd(Int32,Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.DecodeRules::LocalOperandSize(Int32)Int32"] = {
    "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
    "DotNetProve.Core.IlOperands::LocalIndex(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Argument(UInt16,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::ArgumentLoad(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::ArgumentCount(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.IlOperands::ArgumentSlots(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::ArgumentWindow(Int32,Boolean,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ExecutionRules::CallWindow(Int32,Boolean,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::BadSlot(UInt16,UInt16,Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::InvalidArgument(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.IlOperands::InvalidLocal(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean",
}
core_dependencies["DotNetProve.Core.InstructionStream::FoldTarget(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ControlFlow::ForwardTarget(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::ImplicitInt(Int32)Int32"] = {
    "DotNetProve.Core.IlRules::SmallConstant(Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::IsArgument(UInt16)Boolean"] = {
    "DotNetProve.Core.IlOperands::ArgumentIndex(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Jump(Int32,Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::DirectTarget(Int32,Int32,Boolean,Int32)Int32",
    "DotNetProve.Core.IlRules::DirectBranch(Int32)Boolean",
    "DotNetProve.Core.InstructionSemantics::ShortBranch(Int32)Boolean",
    "DotNetProve.Core.InstructionStream::Target(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Local(UInt16,Int32)Int32"] = {
    "DotNetProve.Core.DecodeRules::LocalOperandSize(Int32)Int32",
    "DotNetProve.Core.IlOperands::LocalIndex(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::LocalAction(UInt16)Int32"] = {
    "DotNetProve.Core.IlOperands::LoadsLocal(Int32)Boolean",
    "DotNetProve.Core.IlOperands::StoresLocal(Int32)Boolean",
}
core_dependencies["DotNetProve.Core.InstructionStream::LocalBytes(Int32)Int32"] = {
    "DotNetProve.Core.DecodeRules::LocalOperandSize(Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Next(Int32,UInt16,UInt32,Int32)Int32"] = {
    "DotNetProve.Core.DecodeRules::FixedEnd(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
    "DotNetProve.Core.IlOperands::SwitchInstructionEnd(Int32,UInt32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Operand(UInt16)Int32"] = {
    "DotNetProve.Core.DecodeRules::FixedOperandSize(Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Receiver(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ExecutionRules::ReceiverIndex(Int32,Int32)Int32",
    "DotNetProve.Core.IlRules::ReceiverDepth(Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::TableEnd(Int32,UInt32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::SwitchEnd(Int32,UInt32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.InstructionStream::Target(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ControlFlow::BranchTarget(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ExecutionRules::CallWindow(Int32,Boolean,Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlRules::CallPops(Int32,Boolean,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ExecutionRules::TraceArithmetic(String)Boolean"] = {
    "DotNetProve.Core.ExecutionRules::CanWrap(String)Boolean",
}
core_dependencies["DotNetProve.Core.IlOperands::ArgumentIndex(Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::ArgumentLoad(Int32,Int32)Int32",
    opcode,
}
core_dependencies["DotNetProve.Core.IlOperands::ArgumentSlots(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.IlRules::CallPops(Int32,Boolean,Int32)Int32",
}
core_dependencies["DotNetProve.Core.IlOperands::DirectTarget(Int32,Int32,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.ControlFlow::BranchTarget(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.IlRules::BranchDelta(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.IlOperands::FallsOffEnd(Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.IlRules::FallsThrough(Int32)Boolean",
    "DotNetProve.Core.IlRules::Prefix(Int32)Boolean",
}
core_dependencies["DotNetProve.Core.IlOperands::InvalidArgument(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::ArgumentIndex(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.IlOperands::InvalidLocal(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::LocalIndex(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.IlOperands::SwitchInstructionEnd(Int32,UInt32,Int32)Int32"] = {
    "DotNetProve.Core.IlOperands::InstructionEnd(Int32,Int32,Int32,Int32)Int32",
    "DotNetProve.Core.IlOperands::SwitchSize(UInt32)Int32",
}
core_dependencies["DotNetProve.Core.TextMemory::Bytes(Int32)UInt64"] = {
    "DotNetProve.Core.MemoryRanges::ByteOffset(UInt32,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.TextMemory::Offset(Int32,Boolean)UInt32"] = {
    "DotNetProve.Core.TextMemory::Bytes(Int32)UInt64",
}
core_dependencies["DotNetProve.Core.TextMemory::StoredBytes(UInt64)UInt64"] = {
    "DotNetProve.Core.TextMemory::Bytes(Int32)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLayout::ArrayCapacityForPayload(Int32,Boolean,UInt64,Int32,UInt64)UInt64"] = {
    "DotNetProve.Core.StorageLimits::ElementLimit(Int32,UInt64,UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLayout::ArrayLimit(Int32,Boolean,UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.StorageLayout::ArrayCapacityForPayload(Int32,Boolean,UInt64,Int32,UInt64)UInt64",
    "DotNetProve.Core.StorageLimits::MaxPayload(Int32,Boolean)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLayout::CopyFits(UInt64,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.ByteRanges::FitsOffset(UInt64,Int32)Boolean",
    "DotNetProve.Core.ByteRanges::ScaledBytes(UInt64,Int32)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLayout::InputGrowthLimit(Int32,Boolean,Int32,UInt64)UInt64"] = {
    "DotNetProve.Core.StorageLayout::GrowthCheck(Int32,Boolean)Boolean",
    "DotNetProve.Core.StorageLimits::GrowthCount(Int32,UInt64)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLayout::ReferenceBytes(Int32)Int32"] = {
    "DotNetProve.Core.StorageLimits::StorageBytes(Int32,Boolean,Int32)Int32",
}
core_dependencies["DotNetProve.Core.StorageLayout::RowBytes(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.MemoryRanges::FieldEnd(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.StorageLayout::SequenceStride(Int32,Char,Int32)Int32"] = {
    "DotNetProve.Core.StorageLayout::ReferenceBytes(Int32)Int32",
}
core_dependencies["DotNetProve.Core.StorageLimits::ConcatLimit(Int32)UInt64"] = {
    "DotNetProve.Core.StorageLimits::StringLimit(Int32,UInt64)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLimits::GrowthCount(Int32,UInt64)UInt64"] = {
    "DotNetProve.Core.StorageLimits::BufferRoom(Int32)UInt32",
    "DotNetProve.Core.StorageLimits::GrowthLimit(UInt64,UInt64)UInt64",
}
core_dependencies["DotNetProve.Core.StorageLimits::MaxPayload(Int32,Boolean)UInt64"] = {
    "DotNetProve.Core.QueryRules::wordMask(Int32)UInt64",
    "DotNetProve.Core.StorageLimits::HeaderBytes(Int32,Boolean)UInt64",
    "DotNetProve.Core.StorageLimits::PayloadBytes(UInt64,UInt64)UInt64",
}
core_dependencies["DotNetProve.Core.InitializerRules::FitsSection(Int32,Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.MemoryRanges::FitsRegion(UInt64,UInt64,UInt64)Boolean",
}
core_dependencies["DotNetProve.Core.TableRules::Capacity(Boolean,Boolean,Int32)UInt64"] = {
    "DotNetProve.Core.TableRules::EntryBits(Boolean,Int32)Int32",
    "DotNetProve.Core.QueryRules::wordMask(Int32)UInt64",
}
core_dependencies["DotNetProve.Core.TableRules::CountLimit(Boolean,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.TableRules::Capacity(Boolean,Boolean,Int32)UInt64",
    "DotNetProve.Core.QueryRules::wordMask(Int32)UInt64",
}
core_dependencies["DotNetProve.Core.TableRules::KeyOperation(String,Int32,Boolean)Boolean"] = {
    "DotNetProve.Core.EvidenceRules::|PositiveUpTo|_|(Int32,Int32)Boolean",
    "DotNetProve.Core.TableRules::ReadsValue(String,Int32)Boolean",
}
for method in ("Magnitude(UInt64,Int32)", "NegativeBound(Int32,Int32)"):
    core_dependencies[f"DotNetProve.Core.QueryRules::{method}UInt64"] = {
        "DotNetProve.Core.QueryRules::wordMask(Int32)UInt64",
    }
for method in ("ChangedDependencies(String,Boolean,Boolean)", "VerifiedAt(Int32,Int32,String)",
               "EditorProof(Int32,Boolean,Boolean,String)", "ConditionalCoverage(String,Boolean)"):
    core_dependencies[f"DotNetProve.Core.OutcomePolicy::{method}Boolean"] = {
        "DotNetProve.Core.OutcomePolicy::|ExactProof|_|(String)Boolean",
    }
for method in ("Eligible(Int32,Boolean,Int32,Int32)", "GuardSet(Int32,Boolean,Boolean,Boolean)"):
    core_dependencies[f"DotNetProve.Core.SuggestionRules::{method}Boolean"] = {
        "DotNetProve.Core.EvidenceRules::|PositiveUpTo|_|(Int32,Int32)Boolean",
    }
core_dependencies["DotNetProve.Core.SuggestionRules::Verified(String,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.OutcomePolicy::|ExactProof|_|(String)Boolean",
}
core_dependencies["DotNetProve.Core.SuggestionRules::ValidDomain(String,String)Boolean"] = {
    "DotNetProve.Core.SolverRules::ParseAnswer(String)SolverAnswer",
}
for method in ("InputType", "ResultType"):
    core_dependencies[f"DotNetProve.Core.CandidateRules::{method}(String,Boolean)Boolean"] = {
        "DotNetProve.Core.CandidateRules::Scalar(String)Boolean",
    }
core_dependencies["DotNetProve.Core.CandidateRules::Target(Int32,Int32,Boolean,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.CandidateRules::Comparison(Boolean,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.CandidateRules::ObserveArithmetic(Int32,Int32,Int32,String)Boolean"] = {
    "DotNetProve.Core.SuggestionRules::ArithmeticSymbol(String)String",
}
core_dependencies["DotNetProve.Core.PrimitiveRules::Integral(String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::DecimalInteger(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.PrimitiveRules::Scalar(String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::Integral(String)Boolean",
}
core_dependencies["DotNetProve.Core.HistoryChecks::FieldAllowed(Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.HistoryChecks::FieldEnd(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.HistoryChecks::FieldEnd(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.HistoryChecks::RecordWidth(Int32)Int32",
    "DotNetProve.Core.MachineRules::FieldHigh(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.HistoryChecks::Member(UInt64,Int32)UInt64"] = {
    "DotNetProve.Core.QueryRules::wordMask(Int32)UInt64",
}
core_dependencies["DotNetProve.Core.HistoryChecks::Predicate(Boolean,Int32,Boolean,Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.MachineRules::Predicate(Int32,Boolean,Boolean,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.HistoryChecks::RecordWidth(Int32)Int32"] = {
    "DotNetProve.Core.HistoryChecks::StateWidth(Int32,Boolean,Int32)Int32",
}
core_dependencies["DotNetProve.Core.HistoryChecks::SourceCover(Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.MachineRules::FinalCover(Boolean,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.HistoryChecks::StateWidth(Int32,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.MachineRules::DomainBits(Int32,Boolean,Int32)Int32",
}
core_dependencies["DotNetProve.Core.HistoryChecks::Successor(String)Int32"] = {
    "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
}
core_dependencies["DotNetProve.Core.HistoryChecks::TransitionChecks(Int32,Int32)Int32"] = {
    "DotNetProve.Core.MachineRules::WitnessKind(Int32,Int32,Int32,Boolean)WitnessPart",
}
core_dependencies["DotNetProve.Core.HistoryChecks::ValidInitial(Boolean,String,Boolean)Boolean"] = {
    "DotNetProve.Core.MachineRules::InitialAnswer(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::AtomicIndex(String,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::AtomicArity(String)Int32",
    "DotNetProve.Core.WorkerRules::ArgumentStart(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::AwaiterAddress(Int32,Int32,Int32)Boolean"] = {
    opcode,
}
core_dependencies["DotNetProve.Core.ScheduleSteps::Commute(Int32,Int32,Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleReduction::Independent(Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::FollowWait(Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.WorkerRules::ContainsWorker(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::ForkSetup(Boolean,Boolean,Int32)Boolean"] = {
    opcode,
}
core_dependencies["DotNetProve.Core.ScheduleSteps::LocalInstruction(Int32,Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.IlRules::WorkerInstruction(Int32)Boolean",
    opcode,
}
core_dependencies["DotNetProve.Core.ScheduleSteps::MonitorDepth(Int32,Int32,Int32,Boolean)Int32"] = {
    "DotNetProve.Core.ScheduleReduction::ReleaseDepth(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.WorkerRules::AcquireDepth(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::NextSleep(Int32,Int32,Boolean)Int32"] = {
    "DotNetProve.Core.WorkerRules::IncludeWorker(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::Pruned(Int32,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleReduction::Eligible(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.ScheduleSteps::SpillTarget(Boolean,Int32,Int32)Boolean"] = {
    opcode,
}
core_dependencies["DotNetProve.Core.ScheduleSteps::WaitsForOwner(Int32,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleReduction::CanAcquire(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WaitGraph::BlockingOwner(Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::WaitsForOwner(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WaitGraph::CanCycle(Int32,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleReduction::ValidWorkers(Int32,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.WaitGraph::CycleStart(Int32,Int32,Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.WaitGraph::Owner(Int32,Int32,Int32,Int32,Int32)Int32",
    "DotNetProve.Core.WaitGraph::firstRepeat(Int32,Int32,Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.WaitGraph::Enter(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::MonitorDepth(Int32,Int32,Int32,Boolean)Int32",
    "DotNetProve.Core.WaitGraph::Release(Int32,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.WaitGraph::GateIndex(Int32,Boolean)Int32"] = {
    "DotNetProve.Core.WorkerRules::ArgumentStart(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.WaitGraph::Release(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::MonitorDepth(Int32,Int32,Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.WaitGraph::firstRepeat(Int32,Int32,Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::FollowWait(Int32,Int32,Int32)Boolean",
    "DotNetProve.Core.WorkerRules::IncludeWorker(Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::AtomicField(String,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::AtomicArity(String)Int32",
    "DotNetProve.Core.ScheduleSteps::AtomicIndex(String,Int32,Int32)Int32",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::Candidates(Int32,Int32,Int32,Boolean)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::Pruned(Int32,Int32)Boolean",
    "DotNetProve.Core.WorkerRules::SuccessorCandidates(Int32,Int32,Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::Defer(Int32,Int32,Boolean,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleSteps::NextSleep(Int32,Int32,Boolean)Int32",
    "DotNetProve.Core.WorkerRules::ContainsWorker(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::ExitRegion(Boolean,Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.WorkerRules::RunFinally(Boolean,Int32,Int32,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::Independent(Int32,Int32,Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleSteps::Commute(Int32,Int32,Boolean,Boolean,UInt64,Int32,UInt64,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::Synchronization(Boolean,Int32,Int32,String)Boolean"] = {
    "DotNetProve.Core.PrimitiveRules::FrameworkAssembly(String,Boolean)Boolean",
    "DotNetProve.Core.WorkerRules::SynchronizationSignature(Boolean,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerDispatch::Updated(String)Boolean"] = {
    "DotNetProve.Core.WorkerRules::AtomicOperation(String)String",
    "DotNetProve.Core.WorkerRules::ReturnsUpdated(String)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerRules::AcquireDepth(Int32,Int32,Int32)Int32"] = {
    "DotNetProve.Core.ScheduleReduction::CanAcquire(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerRules::RunFinally(Boolean,Int32,Int32,Int32,Int32)Boolean"] = {
    "DotNetProve.Core.ScheduleReduction::ExitsRegion(Int32,Int32,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerRules::SpecSignature(Boolean,Int32,Int32,Boolean)Boolean"] = {
    "DotNetProve.Core.CandidateRules::Comparison(Boolean,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.WorkerRules::SuccessorCandidates(Int32,Int32,Int32,Boolean)Int32"] = {
    "DotNetProve.Core.ScheduleReduction::Eligible(Int32,Int32)Int32",
    "DotNetProve.Core.ScheduleReduction::SleepCandidates(Int32,Int32,Int32)Int32",
    "DotNetProve.Core.WorkerRules::ContainsWorker(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.OverflowMath::ArithmeticViews(Boolean,IntegerView,Boolean,IntegerView,Boolean,IntegerView)IntegerView"] = {
    "DotNetProve.Core.OverflowMath::Views(IntegerView,IntegerView,IntegerView)IntegerView",
}
core_dependencies["DotNetProve.Core.OverflowMath::ExactArithmeticWidth(Int32)Int32"] = {
    "DotNetProve.Core.OverflowMath::ArithmeticBits(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.TimeRules::Comparison(String)String"] = {
    "DotNetProve.Core.ScalarLayout::OrderOperator(String)String",
}
core_dependencies["DotNetProve.Core.QueryPlan::Complete(Int32,Int32,Int32,Boolean,Boolean)BatchResult"] = {
    "DotNetProve.Core.SolverProtocol::Batch(Int32,Int32,Int32,Boolean,Boolean)BatchResult",
}
core_dependencies["DotNetProve.Core.QueryPlan::CoverageBudget(Int32,Boolean,Boolean)Int32"] = {
    "DotNetProve.Core.SolverProtocol::AfterTrial(Int32)Int32",
    "DotNetProve.Core.SolverProtocol::ProbeBudget(Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.QueryPlan::KeepLocal(String)Boolean"] = {
    "DotNetProve.Core.SolverProtocol::Coverage(String)Reachability",
}
core_dependencies["DotNetProve.Core.QueryPlan::LocalSeconds(Int32)Int32"] = {
    "DotNetProve.Core.SolverRules::FirstPass(Int32,Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.QueryPlan::Match(String,SolverAnswer)Boolean"] = {
    "DotNetProve.Core.SolverRules::CacheMatch(SolverAnswer,SolverAnswer)Boolean",
    "DotNetProve.Core.SolverRules::ParseAnswer(String)SolverAnswer",
}
core_dependencies["DotNetProve.Core.QueryPlan::MillisecondBudget(Boolean,Int32)Int32"] = {
    "DotNetProve.Core.QueryRules::Timeout(Boolean,Int32)Int32",
    "DotNetProve.Core.SolverTimeout::Milliseconds(Int32)Int32",
}
core_dependencies["DotNetProve.Core.QueryPlan::ModelStep(Int32,Char,Int32,Int32)Int32"] = {
    "DotNetProve.Core.SolverRules::ModelDepth(Int32,Char,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.QueryPlan::ReadCache(Int64,Int32)Boolean"] = {
    "DotNetProve.Core.SolverRules::CacheSize(Int64,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.QueryPlan::Recheck(String,Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.SolverProtocol::RetryUniversal(String,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.QueryPlan::ReplaySeconds(Boolean,Int32)Int32"] = {
    "DotNetProve.Core.QueryRules::Timeout(Boolean,Int32)Int32",
    "DotNetProve.Core.SolverRules::FirstPass(Int32,Int32,Boolean)Int32",
}
core_dependencies["DotNetProve.Core.QueryPlan::RetryBudget(String,Int32,Int32)Int32"] = {
    "DotNetProve.Core.QueryRules::Remaining(Int32,Int32)Int32",
    "DotNetProve.Core.SolverProtocol::RetryIsolated(String,Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.QueryPlan::TryMemory(String,Boolean)Boolean"] = {
    "DotNetProve.Core.QueryPlan::Match(String,SolverAnswer)Boolean",
}
core_dependencies["DotNetProve.Core.MachineRules::FieldHigh(Int32,Int32)Int32"] = {
    "DotNetProve.Core.MachineRules::FieldStart(Int32)Int32",
}
core_dependencies["DotNetProve.Core.MachineRules::InitialAnswer(String,Boolean)Boolean"] = {
    "DotNetProve.Core.SolverRules::ParseAnswer(String)SolverAnswer",
}
core_dependencies["DotNetProve.Core.MachineRules::Spec(Boolean,Int32,Int32,Boolean,Int32)Boolean"] = {
    "DotNetProve.Core.CandidateRules::Comparison(Boolean,Int32,Int32)Boolean",
    "DotNetProve.Core.EvidenceRules::|PositiveUpTo|_|(Int32,Int32)Boolean",
}
core_dependencies["DotNetProve.Core.MachineRules::Transition(Boolean,Int32,Int32,Boolean,Boolean,Boolean)Boolean"] = {
    "DotNetProve.Core.MachineRules::CandidateTransition(Boolean,Int32,Boolean)Boolean",
}
core_dependencies["DotNetProve.Core.MachineRules::CheckPartition(String,Boolean)Boolean"] = {
    "DotNetProve.Core.OutcomePolicy::|ExactProof|_|(String)Boolean",
}
core_dependencies["DotNetProve.Core.SymbolicRules::FoldOr(Boolean,Boolean,Boolean,Boolean)BooleanFold"] = {
    "DotNetProve.Core.SymbolicRules::FoldAnd(Boolean,Boolean,Boolean,Boolean)BooleanFold",
}
core_dependencies["DotNetProve.Core.SymbolicRules::CanResizeWord(Int32,Int32)Boolean"] = {
    "DotNetProve.Core.EvidenceRules::|PositiveUpTo|_|(Int32,Int32)Boolean",
}
seen = {32: set(), 64: set()}
for check in checks:
    width, signature = check["width"], check["signature"]
    if (check["status"] != "proved" or not check["expectationMet"] or check["expectedFailure"] or check["diagnostics"]
            or check["problems"] or width not in seen or signature in seen[width]):
        sys.exit(f"Unexpected self-check: {check}")
    assembly = "DotNetProve.Core" if signature.startswith("DotNetProve.Core.") else "DotNetProve"
    if check["assembly"] != assembly:
        sys.exit(f"Expected {signature} in {assembly}, got {check['assembly']}")
    seen[width].add(signature)
    missing = (callers.get(signature, set()) | core_dependencies.get(signature, set())) - set(check["dependencies"])
    if missing:
        sys.exit(f"{signature} no longer checks {missing} at {width} bits")
    print(f"ok   {check['method']} (nint {width}): {check['message']}")
if seen[32] != seen[64]:
    sys.exit(f"Missing width for {seen[32] ^ seen[64]}")
# A caller can only rely on a contract proved in the same width model.
# Include full signatures so an overload cannot stand in for the dependency.
for check in checks:
    missing = set(check["dependencies"]) - seen[check["width"]]
    if missing:
        sys.exit(f"Missing dependencies of {check['signature']} at {check['width']} bits: {missing}")
missing_references = references - seen[32]
if missing_references:
    sys.exit(f"Missing self-proof references: {missing_references}")
missing_callers = (callers.keys() | core_dependencies.keys()) - seen[32]
if missing_callers:
    sys.exit(f"Missing self-proof callers: {missing_callers}")
production = seen[32] - references - callers.keys()
if len(production) < 539:
    sys.exit(f"Only {len(production)} production methods proved, expected at least 539")
print(f"ok   {len(production)} production methods, {len(references)} references and "
      f"{len(callers)} caller checks proved at 32 and 64 bits", file=sys.stderr)

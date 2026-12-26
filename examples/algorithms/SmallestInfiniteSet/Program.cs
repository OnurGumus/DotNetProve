var random = new Random(2336);
for (int round = 0; round < 80; round++)
{
    var set = new SmallestInfiniteSet();
    var model = new SortedSet<int>(Enumerable.Range(1, 1001));
    for (int i = 0; i < 1000; i++)
    {
        if (round == 0 || random.Next(3) != 0)
        {
            if (set.PopSmallest() != model.Min) throw new Exception($"Step {i}");
            model.Remove(model.Min);
        }
        else
        {
            int num = random.Next(1, 1001);
            model.Add(num);
            set.AddBack(num);
            if (++i < 1000) set.AddBack(num);
        }
    }
}
Console.WriteLine("Smallest Number in Infinite Set passed.");

public class Solution
{
    /// <summary>Checks each child's chance of tying or beating the original leader.</summary>
    /// <param name="candies">The starting counts for 2 to 100 children, each from 1 to 100.</param>
    /// <param name="extraCandies">The 1 to 50 candies awarded in each independent scenario.</param>
    /// <returns>One flag per child, in the original order. A tie counts as success.</returns>
    public IList<bool> KidsWithCandies(int[] candies, int extraCandies)
    {
        // Only the chosen child's count can increase. Comparing with the
        // original maximum therefore works even for the leader herself.
        int most = candies.Max();
        var result = new bool[candies.Length];
        for (int i = 0; i < candies.Length; i++)
            result[i] = candies[i] + extraCandies >= most;
        return result;
    }
}

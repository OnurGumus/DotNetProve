/// <summary>LeetCode 605. Decide whether a row has space for n more flowers.</summary>
public class Solution
{
    /// <summary>Plants at the first legal opportunity, leaving the input unchanged.</summary>
    /// <param name="flowerbed">One to 20,000 plots. Ones mark existing flowers, with no adjacent ones.</param>
    /// <param name="n">The requested number of additions, from zero to the row length.</param>
    /// <returns>True when at least n new flowers fit without sharing an edge.</returns>
    /// <remarks>The earliest available plot is safe to take. Moving the first
    /// planned flower to that plot leaves at least as much space on its right.</remarks>
    public bool CanPlaceFlowers(int[] flowerbed, int n)
    {
        int count = 0;
        bool plantedLeft = false;
        for (int i = 0; i < flowerbed.Length; i++)
        {
            // Only a new flower on the immediate left can change the
            // availability we read from the original row.
            bool plant = !plantedLeft && flowerbed[i] == 0 &&
                (i == 0 || flowerbed[i - 1] == 0) &&
                (i + 1 == flowerbed.Length || flowerbed[i + 1] == 0);
            if (plant) count++;
            plantedLeft = plant;
        }
        return count >= n;
    }
}

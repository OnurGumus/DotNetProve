/// <summary>LeetCode 1732. Find the highest point of a ride that starts at altitude zero.</summary>
public class Solution
{
    /// <summary>After each leg, compare the new altitude with the best point visited so far.</summary>
    /// <param name="gain">One to 100 changes in elevation, each from −100 through 100.</param>
    public int LargestAltitude(int[] gain)
    {
        int altitude = 0, highest = 0;
        for (int i = 0; i < gain.Length; i++)
        {
            altitude += gain[i];
            if (altitude > highest) highest = altitude;
        }
        return highest;
    }
}

// Independent model. Track a complete board and a board missing one corner.
long full = 1, prev = 1, gap = 0;
for (int width = 1; width <= 1000; width++)
{
    if (width > 1)
        (prev,full,gap) = (full,(full+prev+2*gap)%1000000007,(gap+prev)%1000000007);
    if (new Solution().NumTilings(width) != full) throw new Exception();
}
Console.WriteLine("Domino and Tromino Tiling passed.");

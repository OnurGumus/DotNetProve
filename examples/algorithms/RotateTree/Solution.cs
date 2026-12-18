public class Quad
{
    public Quad? NW, NE, SE, SW;
}

public class Solution
{
    public Quad? RotateClockwise(Quad? root)
    {
        if (root == null) return null;
        var nw = root.NW;
        root.NW = RotateClockwise(root.SW);
        root.SW = RotateClockwise(root.SE);
        root.SE = RotateClockwise(root.NE);
        root.NE = RotateClockwise(nw);
        return root;
    }
}

module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From1536
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [1536,1920)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From1536

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_1536_1920

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell1536, cell1536_ok⟩, ⟨cell1537, cell1537_ok⟩, ⟨cell1538, cell1538_ok⟩, ⟨cell1539, cell1539_ok⟩, ⟨cell1540, cell1540_ok⟩, ⟨cell1541, cell1541_ok⟩, ⟨cell1542, cell1542_ok⟩, ⟨cell1543, cell1543_ok⟩, ⟨cell1544, cell1544_ok⟩, ⟨cell1545, cell1545_ok⟩, ⟨cell1546, cell1546_ok⟩, ⟨cell1547, cell1547_ok⟩],
  #[⟨cell1548, cell1548_ok⟩, ⟨cell1549, cell1549_ok⟩, ⟨cell1550, cell1550_ok⟩, ⟨cell1551, cell1551_ok⟩, ⟨cell1552, cell1552_ok⟩, ⟨cell1553, cell1553_ok⟩, ⟨cell1554, cell1554_ok⟩, ⟨cell1555, cell1555_ok⟩, ⟨cell1556, cell1556_ok⟩, ⟨cell1557, cell1557_ok⟩, ⟨cell1558, cell1558_ok⟩, ⟨cell1559, cell1559_ok⟩],
  #[⟨cell1560, cell1560_ok⟩, ⟨cell1561, cell1561_ok⟩, ⟨cell1562, cell1562_ok⟩, ⟨cell1563, cell1563_ok⟩, ⟨cell1564, cell1564_ok⟩, ⟨cell1565, cell1565_ok⟩, ⟨cell1566, cell1566_ok⟩, ⟨cell1567, cell1567_ok⟩, ⟨cell1568, cell1568_ok⟩, ⟨cell1569, cell1569_ok⟩, ⟨cell1570, cell1570_ok⟩, ⟨cell1571, cell1571_ok⟩],
  #[⟨cell1572, cell1572_ok⟩, ⟨cell1573, cell1573_ok⟩, ⟨cell1574, cell1574_ok⟩, ⟨cell1575, cell1575_ok⟩, ⟨cell1576, cell1576_ok⟩, ⟨cell1577, cell1577_ok⟩, ⟨cell1578, cell1578_ok⟩, ⟨cell1579, cell1579_ok⟩, ⟨cell1580, cell1580_ok⟩, ⟨cell1581, cell1581_ok⟩, ⟨cell1582, cell1582_ok⟩, ⟨cell1583, cell1583_ok⟩],
  #[⟨cell1584, cell1584_ok⟩, ⟨cell1585, cell1585_ok⟩, ⟨cell1586, cell1586_ok⟩, ⟨cell1587, cell1587_ok⟩, ⟨cell1588, cell1588_ok⟩, ⟨cell1589, cell1589_ok⟩, ⟨cell1590, cell1590_ok⟩, ⟨cell1591, cell1591_ok⟩, ⟨cell1592, cell1592_ok⟩, ⟨cell1593, cell1593_ok⟩, ⟨cell1594, cell1594_ok⟩, ⟨cell1595, cell1595_ok⟩],
  #[⟨cell1596, cell1596_ok⟩, ⟨cell1597, cell1597_ok⟩, ⟨cell1598, cell1598_ok⟩, ⟨cell1599, cell1599_ok⟩, ⟨cell1600, cell1600_ok⟩, ⟨cell1601, cell1601_ok⟩, ⟨cell1602, cell1602_ok⟩, ⟨cell1603, cell1603_ok⟩, ⟨cell1604, cell1604_ok⟩, ⟨cell1605, cell1605_ok⟩, ⟨cell1606, cell1606_ok⟩, ⟨cell1607, cell1607_ok⟩],
  #[⟨cell1608, cell1608_ok⟩, ⟨cell1609, cell1609_ok⟩, ⟨cell1610, cell1610_ok⟩, ⟨cell1611, cell1611_ok⟩, ⟨cell1612, cell1612_ok⟩, ⟨cell1613, cell1613_ok⟩, ⟨cell1614, cell1614_ok⟩, ⟨cell1615, cell1615_ok⟩, ⟨cell1616, cell1616_ok⟩, ⟨cell1617, cell1617_ok⟩, ⟨cell1618, cell1618_ok⟩, ⟨cell1619, cell1619_ok⟩],
  #[⟨cell1620, cell1620_ok⟩, ⟨cell1621, cell1621_ok⟩, ⟨cell1622, cell1622_ok⟩, ⟨cell1623, cell1623_ok⟩, ⟨cell1624, cell1624_ok⟩, ⟨cell1625, cell1625_ok⟩, ⟨cell1626, cell1626_ok⟩, ⟨cell1627, cell1627_ok⟩, ⟨cell1628, cell1628_ok⟩, ⟨cell1629, cell1629_ok⟩, ⟨cell1630, cell1630_ok⟩, ⟨cell1631, cell1631_ok⟩],
  #[⟨cell1632, cell1632_ok⟩, ⟨cell1633, cell1633_ok⟩, ⟨cell1634, cell1634_ok⟩, ⟨cell1635, cell1635_ok⟩, ⟨cell1636, cell1636_ok⟩, ⟨cell1637, cell1637_ok⟩, ⟨cell1638, cell1638_ok⟩, ⟨cell1639, cell1639_ok⟩, ⟨cell1640, cell1640_ok⟩, ⟨cell1641, cell1641_ok⟩, ⟨cell1642, cell1642_ok⟩, ⟨cell1643, cell1643_ok⟩],
  #[⟨cell1644, cell1644_ok⟩, ⟨cell1645, cell1645_ok⟩, ⟨cell1646, cell1646_ok⟩, ⟨cell1647, cell1647_ok⟩, ⟨cell1648, cell1648_ok⟩, ⟨cell1649, cell1649_ok⟩, ⟨cell1650, cell1650_ok⟩, ⟨cell1651, cell1651_ok⟩, ⟨cell1652, cell1652_ok⟩, ⟨cell1653, cell1653_ok⟩, ⟨cell1654, cell1654_ok⟩, ⟨cell1655, cell1655_ok⟩],
  #[⟨cell1656, cell1656_ok⟩, ⟨cell1657, cell1657_ok⟩, ⟨cell1658, cell1658_ok⟩, ⟨cell1659, cell1659_ok⟩, ⟨cell1660, cell1660_ok⟩, ⟨cell1661, cell1661_ok⟩, ⟨cell1662, cell1662_ok⟩, ⟨cell1663, cell1663_ok⟩, ⟨cell1664, cell1664_ok⟩, ⟨cell1665, cell1665_ok⟩, ⟨cell1666, cell1666_ok⟩, ⟨cell1667, cell1667_ok⟩],
  #[⟨cell1668, cell1668_ok⟩, ⟨cell1669, cell1669_ok⟩, ⟨cell1670, cell1670_ok⟩, ⟨cell1671, cell1671_ok⟩, ⟨cell1672, cell1672_ok⟩, ⟨cell1673, cell1673_ok⟩, ⟨cell1674, cell1674_ok⟩, ⟨cell1675, cell1675_ok⟩, ⟨cell1676, cell1676_ok⟩, ⟨cell1677, cell1677_ok⟩, ⟨cell1678, cell1678_ok⟩, ⟨cell1679, cell1679_ok⟩],
  #[⟨cell1680, cell1680_ok⟩, ⟨cell1681, cell1681_ok⟩, ⟨cell1682, cell1682_ok⟩, ⟨cell1683, cell1683_ok⟩, ⟨cell1684, cell1684_ok⟩, ⟨cell1685, cell1685_ok⟩, ⟨cell1686, cell1686_ok⟩, ⟨cell1687, cell1687_ok⟩, ⟨cell1688, cell1688_ok⟩, ⟨cell1689, cell1689_ok⟩, ⟨cell1690, cell1690_ok⟩, ⟨cell1691, cell1691_ok⟩],
  #[⟨cell1692, cell1692_ok⟩, ⟨cell1693, cell1693_ok⟩, ⟨cell1694, cell1694_ok⟩, ⟨cell1695, cell1695_ok⟩, ⟨cell1696, cell1696_ok⟩, ⟨cell1697, cell1697_ok⟩, ⟨cell1698, cell1698_ok⟩, ⟨cell1699, cell1699_ok⟩, ⟨cell1700, cell1700_ok⟩, ⟨cell1701, cell1701_ok⟩, ⟨cell1702, cell1702_ok⟩, ⟨cell1703, cell1703_ok⟩],
  #[⟨cell1704, cell1704_ok⟩, ⟨cell1705, cell1705_ok⟩, ⟨cell1706, cell1706_ok⟩, ⟨cell1707, cell1707_ok⟩, ⟨cell1708, cell1708_ok⟩, ⟨cell1709, cell1709_ok⟩, ⟨cell1710, cell1710_ok⟩, ⟨cell1711, cell1711_ok⟩, ⟨cell1712, cell1712_ok⟩, ⟨cell1713, cell1713_ok⟩, ⟨cell1714, cell1714_ok⟩, ⟨cell1715, cell1715_ok⟩],
  #[⟨cell1716, cell1716_ok⟩, ⟨cell1717, cell1717_ok⟩, ⟨cell1718, cell1718_ok⟩, ⟨cell1719, cell1719_ok⟩, ⟨cell1720, cell1720_ok⟩, ⟨cell1721, cell1721_ok⟩, ⟨cell1722, cell1722_ok⟩, ⟨cell1723, cell1723_ok⟩, ⟨cell1724, cell1724_ok⟩, ⟨cell1725, cell1725_ok⟩, ⟨cell1726, cell1726_ok⟩, ⟨cell1727, cell1727_ok⟩],
  #[⟨cell1728, cell1728_ok⟩, ⟨cell1729, cell1729_ok⟩, ⟨cell1730, cell1730_ok⟩, ⟨cell1731, cell1731_ok⟩, ⟨cell1732, cell1732_ok⟩, ⟨cell1733, cell1733_ok⟩, ⟨cell1734, cell1734_ok⟩, ⟨cell1735, cell1735_ok⟩, ⟨cell1736, cell1736_ok⟩, ⟨cell1737, cell1737_ok⟩, ⟨cell1738, cell1738_ok⟩, ⟨cell1739, cell1739_ok⟩],
  #[⟨cell1740, cell1740_ok⟩, ⟨cell1741, cell1741_ok⟩, ⟨cell1742, cell1742_ok⟩, ⟨cell1743, cell1743_ok⟩, ⟨cell1744, cell1744_ok⟩, ⟨cell1745, cell1745_ok⟩, ⟨cell1746, cell1746_ok⟩, ⟨cell1747, cell1747_ok⟩, ⟨cell1748, cell1748_ok⟩, ⟨cell1749, cell1749_ok⟩, ⟨cell1750, cell1750_ok⟩, ⟨cell1751, cell1751_ok⟩],
  #[⟨cell1752, cell1752_ok⟩, ⟨cell1753, cell1753_ok⟩, ⟨cell1754, cell1754_ok⟩, ⟨cell1755, cell1755_ok⟩, ⟨cell1756, cell1756_ok⟩, ⟨cell1757, cell1757_ok⟩, ⟨cell1758, cell1758_ok⟩, ⟨cell1759, cell1759_ok⟩, ⟨cell1760, cell1760_ok⟩, ⟨cell1761, cell1761_ok⟩, ⟨cell1762, cell1762_ok⟩, ⟨cell1763, cell1763_ok⟩],
  #[⟨cell1764, cell1764_ok⟩, ⟨cell1765, cell1765_ok⟩, ⟨cell1766, cell1766_ok⟩, ⟨cell1767, cell1767_ok⟩, ⟨cell1768, cell1768_ok⟩, ⟨cell1769, cell1769_ok⟩, ⟨cell1770, cell1770_ok⟩, ⟨cell1771, cell1771_ok⟩, ⟨cell1772, cell1772_ok⟩, ⟨cell1773, cell1773_ok⟩, ⟨cell1774, cell1774_ok⟩, ⟨cell1775, cell1775_ok⟩],
  #[⟨cell1776, cell1776_ok⟩, ⟨cell1777, cell1777_ok⟩, ⟨cell1778, cell1778_ok⟩, ⟨cell1779, cell1779_ok⟩, ⟨cell1780, cell1780_ok⟩, ⟨cell1781, cell1781_ok⟩, ⟨cell1782, cell1782_ok⟩, ⟨cell1783, cell1783_ok⟩, ⟨cell1784, cell1784_ok⟩, ⟨cell1785, cell1785_ok⟩, ⟨cell1786, cell1786_ok⟩, ⟨cell1787, cell1787_ok⟩],
  #[⟨cell1788, cell1788_ok⟩, ⟨cell1789, cell1789_ok⟩, ⟨cell1790, cell1790_ok⟩, ⟨cell1791, cell1791_ok⟩, ⟨cell1792, cell1792_ok⟩, ⟨cell1793, cell1793_ok⟩, ⟨cell1794, cell1794_ok⟩, ⟨cell1795, cell1795_ok⟩, ⟨cell1796, cell1796_ok⟩, ⟨cell1797, cell1797_ok⟩, ⟨cell1798, cell1798_ok⟩, ⟨cell1799, cell1799_ok⟩],
  #[⟨cell1800, cell1800_ok⟩, ⟨cell1801, cell1801_ok⟩, ⟨cell1802, cell1802_ok⟩, ⟨cell1803, cell1803_ok⟩, ⟨cell1804, cell1804_ok⟩, ⟨cell1805, cell1805_ok⟩, ⟨cell1806, cell1806_ok⟩, ⟨cell1807, cell1807_ok⟩, ⟨cell1808, cell1808_ok⟩, ⟨cell1809, cell1809_ok⟩, ⟨cell1810, cell1810_ok⟩, ⟨cell1811, cell1811_ok⟩],
  #[⟨cell1812, cell1812_ok⟩, ⟨cell1813, cell1813_ok⟩, ⟨cell1814, cell1814_ok⟩, ⟨cell1815, cell1815_ok⟩, ⟨cell1816, cell1816_ok⟩, ⟨cell1817, cell1817_ok⟩, ⟨cell1818, cell1818_ok⟩, ⟨cell1819, cell1819_ok⟩, ⟨cell1820, cell1820_ok⟩, ⟨cell1821, cell1821_ok⟩, ⟨cell1822, cell1822_ok⟩, ⟨cell1823, cell1823_ok⟩],
  #[⟨cell1824, cell1824_ok⟩, ⟨cell1825, cell1825_ok⟩, ⟨cell1826, cell1826_ok⟩, ⟨cell1827, cell1827_ok⟩, ⟨cell1828, cell1828_ok⟩, ⟨cell1829, cell1829_ok⟩, ⟨cell1830, cell1830_ok⟩, ⟨cell1831, cell1831_ok⟩, ⟨cell1832, cell1832_ok⟩, ⟨cell1833, cell1833_ok⟩, ⟨cell1834, cell1834_ok⟩, ⟨cell1835, cell1835_ok⟩],
  #[⟨cell1836, cell1836_ok⟩, ⟨cell1837, cell1837_ok⟩, ⟨cell1838, cell1838_ok⟩, ⟨cell1839, cell1839_ok⟩, ⟨cell1840, cell1840_ok⟩, ⟨cell1841, cell1841_ok⟩, ⟨cell1842, cell1842_ok⟩, ⟨cell1843, cell1843_ok⟩, ⟨cell1844, cell1844_ok⟩, ⟨cell1845, cell1845_ok⟩, ⟨cell1846, cell1846_ok⟩, ⟨cell1847, cell1847_ok⟩],
  #[⟨cell1848, cell1848_ok⟩, ⟨cell1849, cell1849_ok⟩, ⟨cell1850, cell1850_ok⟩, ⟨cell1851, cell1851_ok⟩, ⟨cell1852, cell1852_ok⟩, ⟨cell1853, cell1853_ok⟩, ⟨cell1854, cell1854_ok⟩, ⟨cell1855, cell1855_ok⟩, ⟨cell1856, cell1856_ok⟩, ⟨cell1857, cell1857_ok⟩, ⟨cell1858, cell1858_ok⟩, ⟨cell1859, cell1859_ok⟩],
  #[⟨cell1860, cell1860_ok⟩, ⟨cell1861, cell1861_ok⟩, ⟨cell1862, cell1862_ok⟩, ⟨cell1863, cell1863_ok⟩, ⟨cell1864, cell1864_ok⟩, ⟨cell1865, cell1865_ok⟩, ⟨cell1866, cell1866_ok⟩, ⟨cell1867, cell1867_ok⟩, ⟨cell1868, cell1868_ok⟩, ⟨cell1869, cell1869_ok⟩, ⟨cell1870, cell1870_ok⟩, ⟨cell1871, cell1871_ok⟩],
  #[⟨cell1872, cell1872_ok⟩, ⟨cell1873, cell1873_ok⟩, ⟨cell1874, cell1874_ok⟩, ⟨cell1875, cell1875_ok⟩, ⟨cell1876, cell1876_ok⟩, ⟨cell1877, cell1877_ok⟩, ⟨cell1878, cell1878_ok⟩, ⟨cell1879, cell1879_ok⟩, ⟨cell1880, cell1880_ok⟩, ⟨cell1881, cell1881_ok⟩, ⟨cell1882, cell1882_ok⟩, ⟨cell1883, cell1883_ok⟩],
  #[⟨cell1884, cell1884_ok⟩, ⟨cell1885, cell1885_ok⟩, ⟨cell1886, cell1886_ok⟩, ⟨cell1887, cell1887_ok⟩, ⟨cell1888, cell1888_ok⟩, ⟨cell1889, cell1889_ok⟩, ⟨cell1890, cell1890_ok⟩, ⟨cell1891, cell1891_ok⟩, ⟨cell1892, cell1892_ok⟩, ⟨cell1893, cell1893_ok⟩, ⟨cell1894, cell1894_ok⟩, ⟨cell1895, cell1895_ok⟩],
  #[⟨cell1896, cell1896_ok⟩, ⟨cell1897, cell1897_ok⟩, ⟨cell1898, cell1898_ok⟩, ⟨cell1899, cell1899_ok⟩, ⟨cell1900, cell1900_ok⟩, ⟨cell1901, cell1901_ok⟩, ⟨cell1902, cell1902_ok⟩, ⟨cell1903, cell1903_ok⟩, ⟨cell1904, cell1904_ok⟩, ⟨cell1905, cell1905_ok⟩, ⟨cell1906, cell1906_ok⟩, ⟨cell1907, cell1907_ok⟩],
  #[⟨cell1908, cell1908_ok⟩, ⟨cell1909, cell1909_ok⟩, ⟨cell1910, cell1910_ok⟩, ⟨cell1911, cell1911_ok⟩, ⟨cell1912, cell1912_ok⟩, ⟨cell1913, cell1913_ok⟩, ⟨cell1914, cell1914_ok⟩, ⟨cell1915, cell1915_ok⟩, ⟨cell1916, cell1916_ok⟩, ⟨cell1917, cell1917_ok⟩, ⟨cell1918, cell1918_ok⟩, ⟨cell1919, cell1919_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-1536
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell1536, cell1536_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok1536 : checkRange 1536 agrees 32 = true := by decide +kernel

private theorem ok1568 : checkRange 1568 agrees 32 = true := by decide +kernel

private theorem ok1600 : checkRange 1600 agrees 32 = true := by decide +kernel

private theorem ok1632 : checkRange 1632 agrees 32 = true := by decide +kernel

private theorem ok1664 : checkRange 1664 agrees 32 = true := by decide +kernel

private theorem ok1696 : checkRange 1696 agrees 32 = true := by decide +kernel

private theorem ok1728 : checkRange 1728 agrees 32 = true := by decide +kernel

private theorem ok1760 : checkRange 1760 agrees 32 = true := by decide +kernel

private theorem ok1792 : checkRange 1792 agrees 32 = true := by decide +kernel

private theorem ok1824 : checkRange 1824 agrees 32 = true := by decide +kernel

private theorem ok1856 : checkRange 1856 agrees 32 = true := by decide +kernel

private theorem ok1888 : checkRange 1888 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 1536 agrees 384 = true :=
  (checked_append 1536 agrees 192 192
    (checked_append 1536 agrees 96 96
    (checked_append 1536 agrees 32 64
    ok1536 (checked_append 1568 agrees 32 32
    ok1568 ok1600)) (checked_append 1632 agrees 32 64
    ok1632 (checked_append 1664 agrees 32 32
    ok1664 ok1696))) (checked_append 1728 agrees 96 96
    (checked_append 1728 agrees 32 64
    ok1728 (checked_append 1760 agrees 32 32
    ok1760 ok1792)) (checked_append 1824 agrees 32 64
    ok1824 (checked_append 1856 agrees 32 32
    ok1856 ok1888))))

theorem supply (j : Nat) (hlo : 1536 ≤ j) (hhi : j < 1920) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 1536 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From1536
end QatlibOpenQuestions.MUB6.TaoRefined

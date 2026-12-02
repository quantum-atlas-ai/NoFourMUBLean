module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_1536_1920

def cell1536 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 20], ![12, 108, 228, 252, 492], 13089970/10^8, 178062815/10^8⟩
theorem cell1536_ok : cell1536.linearCheck = true ∨ cell1536.check = true :=
  Or.inl (by decide +kernel)

def cell1537 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 12], ![12, 108, 228, 276, 300], 13089970/10^8, 171108775/10^8⟩
theorem cell1537_ok : cell1537.linearCheck = true ∨ cell1537.check = true :=
  Or.inl (by decide +kernel)

def cell1538 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 13], ![12, 108, 228, 276, 324], 13089970/10^8, 145012838/10^8⟩
theorem cell1538_ok : cell1538.linearCheck = true ∨ cell1538.check = true :=
  Or.inl (by decide +kernel)

def cell1539 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 14], ![12, 108, 228, 276, 348], 13089970/10^8, 120236813/10^8⟩
theorem cell1539_ok : cell1539.linearCheck = true ∨ cell1539.check = true :=
  Or.inl (by decide +kernel)

def cell1540 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 15], ![12, 108, 228, 276, 372], 13089970/10^8, 100052871/10^8⟩
theorem cell1540_ok : cell1540.linearCheck = true ∨ cell1540.check = true :=
  Or.inl (by decide +kernel)

def cell1541 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 18], ![12, 108, 228, 276, 444], 13089970/10^8, 107786627/10^8⟩
theorem cell1541_ok : cell1541.linearCheck = true ∨ cell1541.check = true :=
  Or.inl (by decide +kernel)

def cell1542 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 19], ![12, 108, 228, 276, 468], 13089970/10^8, 130437202/10^8⟩
theorem cell1542_ok : cell1542.linearCheck = true ∨ cell1542.check = true :=
  Or.inl (by decide +kernel)

def cell1543 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 20], ![12, 108, 228, 276, 492], 13089970/10^8, 156080217/10^8⟩
theorem cell1543_ok : cell1543.linearCheck = true ∨ cell1543.check = true :=
  Or.inl (by decide +kernel)

def cell1544 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 11, 21], ![12, 108, 228, 276, 516], 13089970/10^8, 182095500/10^8⟩
theorem cell1544_ok : cell1544.linearCheck = true ∨ cell1544.check = true :=
  Or.inr (by decide +kernel)

def cell1545 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 12, 12], ![12, 108, 228, 300, 300], 13089970/10^8, 145863708/10^8⟩
theorem cell1545_ok : cell1545.linearCheck = true ∨ cell1545.check = true :=
  Or.inl (by decide +kernel)

def cell1546 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 12, 13], ![12, 108, 228, 300, 324], 13089970/10^8, 119763336/10^8⟩
theorem cell1546_ok : cell1546.linearCheck = true ∨ cell1546.check = true :=
  Or.inl (by decide +kernel)

def cell1547 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 12, 20], ![12, 108, 228, 300, 492], 13089970/10^8, 140782438/10^8⟩
theorem cell1547_ok : cell1547.linearCheck = true ∨ cell1547.check = true :=
  Or.inl (by decide +kernel)

def cell1548 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 12, 21], ![12, 108, 228, 300, 516], 13089970/10^8, 166293923/10^8⟩
theorem cell1548_ok : cell1548.linearCheck = true ∨ cell1548.check = true :=
  Or.inl (by decide +kernel)

def cell1549 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 13, 13], ![12, 108, 228, 324, 324], 13089970/10^8, 93665676/10^8⟩
theorem cell1549_ok : cell1549.linearCheck = true ∨ cell1549.check = true :=
  Or.inl (by decide +kernel)

def cell1550 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 13, 20], ![12, 108, 228, 324, 492], 13089970/10^8, 135616492/10^8⟩
theorem cell1550_ok : cell1550.linearCheck = true ∨ cell1550.check = true :=
  Or.inl (by decide +kernel)

def cell1551 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 13, 21], ![12, 108, 228, 324, 516], 13089970/10^8, 159825915/10^8⟩
theorem cell1551_ok : cell1551.linearCheck = true ∨ cell1551.check = true :=
  Or.inl (by decide +kernel)

def cell1552 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 16, 18], ![12, 108, 228, 396, 444], 13089970/10^8, 135233439/10^8⟩
theorem cell1552_ok : cell1552.linearCheck = true ∨ cell1552.check = true :=
  Or.inl (by decide +kernel)

def cell1553 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 16, 19], ![12, 108, 228, 396, 468], 13089970/10^8, 159151614/10^8⟩
theorem cell1553_ok : cell1553.linearCheck = true ∨ cell1553.check = true :=
  Or.inl (by decide +kernel)

def cell1554 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 16, 20], ![12, 108, 228, 396, 492], 13089970/10^8, 180766167/10^8⟩
theorem cell1554_ok : cell1554.linearCheck = true ∨ cell1554.check = true :=
  Or.inr (by decide +kernel)

def cell1555 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 17, 18], ![12, 108, 228, 420, 444], 13089970/10^8, 161278392/10^8⟩
theorem cell1555_ok : cell1555.linearCheck = true ∨ cell1555.check = true :=
  Or.inl (by decide +kernel)

def cell1556 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 17, 19], ![12, 108, 228, 420, 468], 13089970/10^8, 185019559/10^8⟩
theorem cell1556_ok : cell1556.linearCheck = true ∨ cell1556.check = true :=
  Or.inr (by decide +kernel)

def cell1557 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 18, 18], ![12, 108, 228, 444, 444], 13089970/10^8, 186937167/10^8⟩
theorem cell1557_ok : cell1557.linearCheck = true ∨ cell1557.check = true :=
  Or.inr (by decide +kernel)

def cell1558 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 19, 23], ![12, 108, 228, 468, 564], 13089970/10^8, 301695934/10^8⟩
theorem cell1558_ok : cell1558.linearCheck = true ∨ cell1558.check = true :=
  Or.inr (by decide +kernel)

def cell1559 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 20, 22], ![12, 108, 228, 492, 540], 13089970/10^8, 315129413/10^8⟩
theorem cell1559_ok : cell1559.linearCheck = true ∨ cell1559.check = true :=
  Or.inl (by decide +kernel)

def cell1560 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 21, 21], ![12, 108, 228, 516, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1560_ok : cell1560.linearCheck = true ∨ cell1560.check = true :=
  Or.inl (by decide +kernel)

def cell1561 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 21, 22], ![12, 108, 228, 516, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1561_ok : cell1561.linearCheck = true ∨ cell1561.check = true :=
  Or.inl (by decide +kernel)

def cell1562 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 10, 12], ![12, 108, 252, 252, 300], 13089970/10^8, 175209838/10^8⟩
theorem cell1562_ok : cell1562.linearCheck = true ∨ cell1562.check = true :=
  Or.inl (by decide +kernel)

def cell1563 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 10, 13], ![12, 108, 252, 252, 324], 13089970/10^8, 149105321/10^8⟩
theorem cell1563_ok : cell1563.linearCheck = true ∨ cell1563.check = true :=
  Or.inl (by decide +kernel)

def cell1564 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 10, 20], ![12, 108, 252, 252, 492], 13089970/10^8, 153037841/10^8⟩
theorem cell1564_ok : cell1564.linearCheck = true ∨ cell1564.check = true :=
  Or.inl (by decide +kernel)

def cell1565 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 10, 21], ![12, 108, 252, 252, 516], 13089970/10^8, 179114926/10^8⟩
theorem cell1565_ok : cell1565.linearCheck = true ∨ cell1565.check = true :=
  Or.inl (by decide +kernel)

def cell1566 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 11, 12], ![12, 108, 252, 276, 300], 13089970/10^8, 153262247/10^8⟩
theorem cell1566_ok : cell1566.linearCheck = true ∨ cell1566.check = true :=
  Or.inl (by decide +kernel)

def cell1567 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 11, 13], ![12, 108, 252, 276, 324], 13089970/10^8, 127293322/10^8⟩
theorem cell1567_ok : cell1567.linearCheck = true ∨ cell1567.check = true :=
  Or.inl (by decide +kernel)

def cell1568 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 11, 20], ![12, 108, 252, 276, 492], 13089970/10^8, 131877875/10^8⟩
theorem cell1568_ok : cell1568.linearCheck = true ∨ cell1568.check = true :=
  Or.inl (by decide +kernel)

def cell1569 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 11, 21], ![12, 108, 252, 276, 516], 13089970/10^8, 157711718/10^8⟩
theorem cell1569_ok : cell1569.linearCheck = true ∨ cell1569.check = true :=
  Or.inl (by decide +kernel)

def cell1570 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 11, 22], ![12, 108, 252, 276, 540], 13089970/10^8, 182095500/10^8⟩
theorem cell1570_ok : cell1570.linearCheck = true ∨ cell1570.check = true :=
  Or.inr (by decide +kernel)

def cell1571 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 16, 20], ![12, 108, 252, 396, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell1571_ok : cell1571.linearCheck = true ∨ cell1571.check = true :=
  Or.inl (by decide +kernel)

def cell1572 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 16, 21], ![12, 108, 252, 396, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell1572_ok : cell1572.linearCheck = true ∨ cell1572.check = true :=
  Or.inr (by decide +kernel)

def cell1573 : QuadraticCell :=
  ⟨24, ![0, 4, 10, 18, 18], ![12, 108, 252, 444, 444], 13089970/10^8, 179623213/10^8⟩
theorem cell1573_ok : cell1573.linearCheck = true ∨ cell1573.check = true :=
  Or.inr (by decide +kernel)

def cell1574 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 12], ![12, 108, 276, 276, 300], 13089970/10^8, 132827378/10^8⟩
theorem cell1574_ok : cell1574.linearCheck = true ∨ cell1574.check = true :=
  Or.inl (by decide +kernel)

def cell1575 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 13], ![12, 108, 276, 276, 324], 13089970/10^8, 107413918/10^8⟩
theorem cell1575_ok : cell1575.linearCheck = true ∨ cell1575.check = true :=
  Or.inl (by decide +kernel)

def cell1576 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 20], ![12, 108, 276, 276, 492], 13089970/10^8, 112809281/10^8⟩
theorem cell1576_ok : cell1576.linearCheck = true ∨ cell1576.check = true :=
  Or.inl (by decide +kernel)

def cell1577 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 21], ![12, 108, 276, 276, 516], 13089970/10^8, 137937601/10^8⟩
theorem cell1577_ok : cell1577.linearCheck = true ∨ cell1577.check = true :=
  Or.inl (by decide +kernel)

def cell1578 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 22], ![12, 108, 276, 276, 540], 13089970/10^8, 161232882/10^8⟩
theorem cell1578_ok : cell1578.linearCheck = true ∨ cell1578.check = true :=
  Or.inl (by decide +kernel)

def cell1579 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 11, 23], ![12, 108, 276, 276, 564], 13089970/10^8, 182095500/10^8⟩
theorem cell1579_ok : cell1579.linearCheck = true ∨ cell1579.check = true :=
  Or.inr (by decide +kernel)

def cell1580 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 16, 20], ![12, 108, 276, 396, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell1580_ok : cell1580.linearCheck = true ∨ cell1580.check = true :=
  Or.inl (by decide +kernel)

def cell1581 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 16, 21], ![12, 108, 276, 396, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell1581_ok : cell1581.linearCheck = true ∨ cell1581.check = true :=
  Or.inr (by decide +kernel)

def cell1582 : QuadraticCell :=
  ⟨24, ![0, 4, 11, 18, 18], ![12, 108, 276, 444, 444], 13089970/10^8, 182718475/10^8⟩
theorem cell1582_ok : cell1582.linearCheck = true ∨ cell1582.check = true :=
  Or.inr (by decide +kernel)

def cell1583 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 14, 20], ![12, 108, 300, 348, 492], 13089970/10^8, 129001250/10^8⟩
theorem cell1583_ok : cell1583.linearCheck = true ∨ cell1583.check = true :=
  Or.inl (by decide +kernel)

def cell1584 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 14, 21], ![12, 108, 300, 348, 516], 13089970/10^8, 141352039/10^8⟩
theorem cell1584_ok : cell1584.linearCheck = true ∨ cell1584.check = true :=
  Or.inl (by decide +kernel)

def cell1585 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 14, 22], ![12, 108, 300, 348, 540], 13089970/10^8, 151471728/10^8⟩
theorem cell1585_ok : cell1585.linearCheck = true ∨ cell1585.check = true :=
  Or.inl (by decide +kernel)

def cell1586 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 14, 23], ![12, 108, 300, 348, 564], 13089970/10^8, 159151614/10^8⟩
theorem cell1586_ok : cell1586.linearCheck = true ∨ cell1586.check = true :=
  Or.inl (by decide +kernel)

def cell1587 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 15, 20], ![12, 108, 300, 372, 492], 13089970/10^8, 153334709/10^8⟩
theorem cell1587_ok : cell1587.linearCheck = true ∨ cell1587.check = true :=
  Or.inl (by decide +kernel)

def cell1588 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 15, 21], ![12, 108, 300, 372, 516], 13089970/10^8, 163861556/10^8⟩
theorem cell1588_ok : cell1588.linearCheck = true ∨ cell1588.check = true :=
  Or.inl (by decide +kernel)

def cell1589 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 15, 22], ![12, 108, 300, 372, 540], 13089970/10^8, 171642458/10^8⟩
theorem cell1589_ok : cell1589.linearCheck = true ∨ cell1589.check = true :=
  Or.inl (by decide +kernel)

def cell1590 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 15, 23], ![12, 108, 300, 372, 564], 13089970/10^8, 176536687/10^8⟩
theorem cell1590_ok : cell1590.linearCheck = true ∨ cell1590.check = true :=
  Or.inl (by decide +kernel)

def cell1591 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 16], ![12, 108, 300, 396, 396], 13089970/10^8, 111114047/10^8⟩
theorem cell1591_ok : cell1591.linearCheck = true ∨ cell1591.check = true :=
  Or.inl (by decide +kernel)

def cell1592 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 17], ![12, 108, 300, 396, 420], 13089970/10^8, 131869164/10^8⟩
theorem cell1592_ok : cell1592.linearCheck = true ∨ cell1592.check = true :=
  Or.inl (by decide +kernel)

def cell1593 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 18], ![12, 108, 300, 396, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell1593_ok : cell1593.linearCheck = true ∨ cell1593.check = true :=
  Or.inl (by decide +kernel)

def cell1594 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 19], ![12, 108, 300, 396, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell1594_ok : cell1594.linearCheck = true ∨ cell1594.check = true :=
  Or.inl (by decide +kernel)

def cell1595 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 20], ![12, 108, 300, 396, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell1595_ok : cell1595.linearCheck = true ∨ cell1595.check = true :=
  Or.inl (by decide +kernel)

def cell1596 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 21], ![12, 108, 300, 396, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell1596_ok : cell1596.linearCheck = true ∨ cell1596.check = true :=
  Or.inr (by decide +kernel)

def cell1597 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 22], ![12, 108, 300, 396, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell1597_ok : cell1597.linearCheck = true ∨ cell1597.check = true :=
  Or.inr (by decide +kernel)

def cell1598 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 16, 23], ![12, 108, 300, 396, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell1598_ok : cell1598.linearCheck = true ∨ cell1598.check = true :=
  Or.inr (by decide +kernel)

def cell1599 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 17, 17], ![12, 108, 300, 420, 420], 13089970/10^8, 154258187/10^8⟩
theorem cell1599_ok : cell1599.linearCheck = true ∨ cell1599.check = true :=
  Or.inl (by decide +kernel)

def cell1600 : QuadraticCell :=
  ⟨24, ![0, 4, 12, 17, 18], ![12, 108, 300, 420, 444], 13089970/10^8, 174164177/10^8⟩
theorem cell1600_ok : cell1600.linearCheck = true ∨ cell1600.check = true :=
  Or.inl (by decide +kernel)

def cell1601 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 14, 20], ![12, 108, 324, 348, 492], 13089970/10^8, 146128726/10^8⟩
theorem cell1601_ok : cell1601.linearCheck = true ∨ cell1601.check = true :=
  Or.inl (by decide +kernel)

def cell1602 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 14, 21], ![12, 108, 324, 348, 516], 13089970/10^8, 154955469/10^8⟩
theorem cell1602_ok : cell1602.linearCheck = true ∨ cell1602.check = true :=
  Or.inl (by decide +kernel)

def cell1603 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 14, 22], ![12, 108, 324, 348, 540], 13089970/10^8, 161278392/10^8⟩
theorem cell1603_ok : cell1603.linearCheck = true ∨ cell1603.check = true :=
  Or.inl (by decide +kernel)

def cell1604 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 14, 23], ![12, 108, 324, 348, 564], 13089970/10^8, 164972445/10^8⟩
theorem cell1604_ok : cell1604.linearCheck = true ∨ cell1604.check = true :=
  Or.inl (by decide +kernel)

def cell1605 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 15, 20], ![12, 108, 324, 372, 492], 13089970/10^8, 171476468/10^8⟩
theorem cell1605_ok : cell1605.linearCheck = true ∨ cell1605.check = true :=
  Or.inl (by decide +kernel)

def cell1606 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 15, 21], ![12, 108, 324, 372, 516], 13089970/10^8, 179058013/10^8⟩
theorem cell1606_ok : cell1606.linearCheck = true ∨ cell1606.check = true :=
  Or.inl (by decide +kernel)

def cell1607 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 15, 22], ![12, 108, 324, 372, 540], 13089970/10^8, 183598836/10^8⟩
theorem cell1607_ok : cell1607.linearCheck = true ∨ cell1607.check = true :=
  Or.inr (by decide +kernel)

def cell1608 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 15, 23], ![12, 108, 324, 372, 564], 13089970/10^8, 185019559/10^8⟩
theorem cell1608_ok : cell1608.linearCheck = true ∨ cell1608.check = true :=
  Or.inr (by decide +kernel)

def cell1609 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 16, 16], ![12, 108, 324, 396, 396], 13089970/10^8, 136092825/10^8⟩
theorem cell1609_ok : cell1609.linearCheck = true ∨ cell1609.check = true :=
  Or.inl (by decide +kernel)

def cell1610 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 16, 17], ![12, 108, 324, 396, 420], 13089970/10^8, 155710904/10^8⟩
theorem cell1610_ok : cell1610.linearCheck = true ∨ cell1610.check = true :=
  Or.inl (by decide +kernel)

def cell1611 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 16, 18], ![12, 108, 324, 396, 444], 13089970/10^8, 172683800/10^8⟩
theorem cell1611_ok : cell1611.linearCheck = true ∨ cell1611.check = true :=
  Or.inl (by decide +kernel)

def cell1612 : QuadraticCell :=
  ⟨24, ![0, 4, 13, 17, 17], ![12, 108, 324, 420, 420], 13089970/10^8, 177012657/10^8⟩
theorem cell1612_ok : cell1612.linearCheck = true ∨ cell1612.check = true :=
  Or.inl (by decide +kernel)

def cell1613 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 16], ![12, 108, 348, 348, 396], 13089970/10^8, 115990291/10^8⟩
theorem cell1613_ok : cell1613.linearCheck = true ∨ cell1613.check = true :=
  Or.inl (by decide +kernel)

def cell1614 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 17], ![12, 108, 348, 348, 420], 13089970/10^8, 132835425/10^8⟩
theorem cell1614_ok : cell1614.linearCheck = true ∨ cell1614.check = true :=
  Or.inl (by decide +kernel)

def cell1615 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 18], ![12, 108, 348, 348, 444], 13089970/10^8, 147500562/10^8⟩
theorem cell1615_ok : cell1615.linearCheck = true ∨ cell1615.check = true :=
  Or.inl (by decide +kernel)

def cell1616 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 19], ![12, 108, 348, 348, 468], 13089970/10^8, 159709348/10^8⟩
theorem cell1616_ok : cell1616.linearCheck = true ∨ cell1616.check = true :=
  Or.inl (by decide +kernel)

def cell1617 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 20], ![12, 108, 348, 348, 492], 13089970/10^8, 169238379/10^8⟩
theorem cell1617_ok : cell1617.linearCheck = true ∨ cell1617.check = true :=
  Or.inl (by decide +kernel)

def cell1618 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 21], ![12, 108, 348, 348, 516], 13089970/10^8, 175916059/10^8⟩
theorem cell1618_ok : cell1618.linearCheck = true ∨ cell1618.check = true :=
  Or.inl (by decide +kernel)

def cell1619 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 22], ![12, 108, 348, 348, 540], 13089970/10^8, 179623213/10^8⟩
theorem cell1619_ok : cell1619.linearCheck = true ∨ cell1619.check = true :=
  Or.inr (by decide +kernel)

def cell1620 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 14, 23], ![12, 108, 348, 348, 564], 13089970/10^8, 180293992/10^8⟩
theorem cell1620_ok : cell1620.linearCheck = true ∨ cell1620.check = true :=
  Or.inr (by decide +kernel)

def cell1621 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 15, 16], ![12, 108, 348, 372, 396], 13089970/10^8, 140151614/10^8⟩
theorem cell1621_ok : cell1621.linearCheck = true ∨ cell1621.check = true :=
  Or.inl (by decide +kernel)

def cell1622 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 15, 17], ![12, 108, 348, 372, 420], 13089970/10^8, 158159228/10^8⟩
theorem cell1622_ok : cell1622.linearCheck = true ∨ cell1622.check = true :=
  Or.inl (by decide +kernel)

def cell1623 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 15, 18], ![12, 108, 348, 372, 444], 13089970/10^8, 173462590/10^8⟩
theorem cell1623_ok : cell1623.linearCheck = true ∨ cell1623.check = true :=
  Or.inl (by decide +kernel)

def cell1624 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 20, 21], ![12, 108, 348, 492, 516], 13089970/10^8, 313248574/10^8⟩
theorem cell1624_ok : cell1624.linearCheck = true ∨ cell1624.check = true :=
  Or.inl (by decide +kernel)

def cell1625 : QuadraticCell :=
  ⟨24, ![0, 4, 14, 21, 21], ![12, 108, 348, 516, 516], 13089970/10^8, 326017430/10^8⟩
theorem cell1625_ok : cell1625.linearCheck = true ∨ cell1625.check = true :=
  Or.inl (by decide +kernel)

def cell1626 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 15, 16], ![12, 108, 372, 372, 396], 13089970/10^8, 164906546/10^8⟩
theorem cell1626_ok : cell1626.linearCheck = true ∨ cell1626.check = true :=
  Or.inl (by decide +kernel)

def cell1627 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 19, 20], ![12, 108, 372, 468, 492], 13089970/10^8, 311776723/10^8⟩
theorem cell1627_ok : cell1627.linearCheck = true ∨ cell1627.check = true :=
  Or.inl (by decide +kernel)

def cell1628 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 19, 21], ![12, 108, 372, 468, 516], 13089970/10^8, 320449573/10^8⟩
theorem cell1628_ok : cell1628.linearCheck = true ∨ cell1628.check = true :=
  Or.inl (by decide +kernel)

def cell1629 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 19, 22], ![12, 108, 372, 468, 540], 13089970/10^8, 324497230/10^8⟩
theorem cell1629_ok : cell1629.linearCheck = true ∨ cell1629.check = true :=
  Or.inl (by decide +kernel)

def cell1630 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 20, 20], ![12, 108, 372, 492, 492], 13089970/10^8, 326419828/10^8⟩
theorem cell1630_ok : cell1630.linearCheck = true ∨ cell1630.check = true :=
  Or.inl (by decide +kernel)

def cell1631 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 20, 21], ![12, 108, 372, 492, 516], 13089970/10^8, 336674372/10^8⟩
theorem cell1631_ok : cell1631.linearCheck = true ∨ cell1631.check = true :=
  Or.inl (by decide +kernel)

def cell1632 : QuadraticCell :=
  ⟨24, ![0, 4, 15, 21, 21], ![12, 108, 372, 516, 516], 13089970/10^8, 348586185/10^8⟩
theorem cell1632_ok : cell1632.linearCheck = true ∨ cell1632.check = true :=
  Or.inl (by decide +kernel)

def cell1633 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 18, 20], ![12, 108, 396, 444, 492], 13089970/10^8, 319272858/10^8⟩
theorem cell1633_ok : cell1633.linearCheck = true ∨ cell1633.check = true :=
  Or.inl (by decide +kernel)

def cell1634 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 18, 21], ![12, 108, 396, 444, 516], 13089970/10^8, 326482403/10^8⟩
theorem cell1634_ok : cell1634.linearCheck = true ∨ cell1634.check = true :=
  Or.inl (by decide +kernel)

def cell1635 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 18, 22], ![12, 108, 396, 444, 540], 13089970/10^8, 328994711/10^8⟩
theorem cell1635_ok : cell1635.linearCheck = true ∨ cell1635.check = true :=
  Or.inl (by decide +kernel)

def cell1636 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 18, 23], ![12, 108, 396, 444, 564], 13089970/10^8, 326746409/10^8⟩
theorem cell1636_ok : cell1636.linearCheck = true ∨ cell1636.check = true :=
  Or.inl (by decide +kernel)

def cell1637 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 19, 20], ![12, 108, 396, 468, 492], 13089970/10^8, 337864902/10^8⟩
theorem cell1637_ok : cell1637.linearCheck = true ∨ cell1637.check = true :=
  Or.inl (by decide +kernel)

def cell1638 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 19, 21], ![12, 108, 396, 468, 516], 13089970/10^8, 346393789/10^8⟩
theorem cell1638_ok : cell1638.linearCheck = true ∨ cell1638.check = true :=
  Or.inl (by decide +kernel)

def cell1639 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 19, 22], ![12, 108, 396, 468, 540], 13089970/10^8, 350141658/10^8⟩
theorem cell1639_ok : cell1639.linearCheck = true ∨ cell1639.check = true :=
  Or.inl (by decide +kernel)

def cell1640 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 20, 20], ![12, 108, 396, 492, 492], 13089970/10^8, 352390912/10^8⟩
theorem cell1640_ok : cell1640.linearCheck = true ∨ cell1640.check = true :=
  Or.inl (by decide +kernel)

def cell1641 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 20, 21], ![12, 108, 396, 492, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell1641_ok : cell1641.linearCheck = true ∨ cell1641.check = true :=
  Or.inl (by decide +kernel)

def cell1642 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 20, 22], ![12, 108, 396, 492, 540], 13089970/10^8, 367590442/10^8⟩
theorem cell1642_ok : cell1642.linearCheck = true ∨ cell1642.check = true :=
  Or.inl (by decide +kernel)

def cell1643 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 21, 21], ![12, 108, 396, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell1643_ok : cell1643.linearCheck = true ∨ cell1643.check = true :=
  Or.inl (by decide +kernel)

def cell1644 : QuadraticCell :=
  ⟨24, ![0, 4, 16, 21, 22], ![12, 108, 396, 516, 540], 13089970/10^8, 380729189/10^8⟩
theorem cell1644_ok : cell1644.linearCheck = true ∨ cell1644.check = true :=
  Or.inl (by decide +kernel)

def cell1645 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 17, 19], ![12, 108, 420, 420, 468], 13089970/10^8, 310806457/10^8⟩
theorem cell1645_ok : cell1645.linearCheck = true ∨ cell1645.check = true :=
  Or.inl (by decide +kernel)

def cell1646 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 17, 20], ![12, 108, 420, 420, 492], 13089970/10^8, 322073320/10^8⟩
theorem cell1646_ok : cell1646.linearCheck = true ∨ cell1646.check = true :=
  Or.inl (by decide +kernel)

def cell1647 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 17, 21], ![12, 108, 420, 420, 516], 13089970/10^8, 328792557/10^8⟩
theorem cell1647_ok : cell1647.linearCheck = true ∨ cell1647.check = true :=
  Or.inl (by decide +kernel)

def cell1648 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 17, 22], ![12, 108, 420, 420, 540], 13089970/10^8, 330790846/10^8⟩
theorem cell1648_ok : cell1648.linearCheck = true ∨ cell1648.check = true :=
  Or.inl (by decide +kernel)

def cell1649 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 17, 23], ![12, 108, 420, 420, 564], 13089970/10^8, 328017558/10^8⟩
theorem cell1649_ok : cell1649.linearCheck = true ∨ cell1649.check = true :=
  Or.inl (by decide +kernel)

def cell1650 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 18, 20], ![12, 108, 420, 444, 492], 13089970/10^8, 344417696/10^8⟩
theorem cell1650_ok : cell1650.linearCheck = true ∨ cell1650.check = true :=
  Or.inl (by decide +kernel)

def cell1651 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 18, 21], ![12, 108, 420, 444, 516], 13089970/10^8, 352080437/10^8⟩
theorem cell1651_ok : cell1651.linearCheck = true ∨ cell1651.check = true :=
  Or.inl (by decide +kernel)

def cell1652 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 18, 22], ![12, 108, 420, 444, 540], 13089970/10^8, 354908659/10^8⟩
theorem cell1652_ok : cell1652.linearCheck = true ∨ cell1652.check = true :=
  Or.inl (by decide +kernel)

def cell1653 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 18, 23], ![12, 108, 420, 444, 564], 13089970/10^8, 352825527/10^8⟩
theorem cell1653_ok : cell1653.linearCheck = true ∨ cell1653.check = true :=
  Or.inl (by decide +kernel)

def cell1654 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 19, 20], ![12, 108, 420, 468, 492], 13089970/10^8, 363347557/10^8⟩
theorem cell1654_ok : cell1654.linearCheck = true ∨ cell1654.check = true :=
  Or.inl (by decide +kernel)

def cell1655 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 19, 21], ![12, 108, 420, 468, 516], 13089970/10^8, 372208136/10^8⟩
theorem cell1655_ok : cell1655.linearCheck = true ∨ cell1655.check = true :=
  Or.inl (by decide +kernel)

def cell1656 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 19, 22], ![12, 108, 420, 468, 540], 13089970/10^8, 376167757/10^8⟩
theorem cell1656_ok : cell1656.linearCheck = true ∨ cell1656.check = true :=
  Or.inl (by decide +kernel)

def cell1657 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 20, 20], ![12, 108, 420, 492, 492], 13089970/10^8, 378169107/10^8⟩
theorem cell1657_ok : cell1657.linearCheck = true ∨ cell1657.check = true :=
  Or.inl (by decide +kernel)

def cell1658 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 20, 21], ![12, 108, 420, 492, 516], 13089970/10^8, 388388784/10^8⟩
theorem cell1658_ok : cell1658.linearCheck = true ∨ cell1658.check = true :=
  Or.inl (by decide +kernel)

def cell1659 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 20, 22], ![12, 108, 420, 492, 540], 13089970/10^8, 393687054/10^8⟩
theorem cell1659_ok : cell1659.linearCheck = true ∨ cell1659.check = true :=
  Or.inl (by decide +kernel)

def cell1660 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 21, 21], ![12, 108, 420, 516, 516], 13089970/10^8, 400053481/10^8⟩
theorem cell1660_ok : cell1660.linearCheck = true ∨ cell1660.check = true :=
  Or.inl (by decide +kernel)

def cell1661 : QuadraticCell :=
  ⟨24, ![0, 4, 17, 21, 22], ![12, 108, 420, 516, 540], 13089970/10^8, 406820553/10^8⟩
theorem cell1661_ok : cell1661.linearCheck = true ∨ cell1661.check = true :=
  Or.inl (by decide +kernel)

def cell1662 : QuadraticCell :=
  ⟨24, ![0, 4, 18, 18, 20], ![12, 108, 444, 444, 492], 13089970/10^8, 367258549/10^8⟩
theorem cell1662_ok : cell1662.linearCheck = true ∨ cell1662.check = true :=
  Or.inl (by decide +kernel)

def cell1663 : QuadraticCell :=
  ⟨24, ![0, 4, 18, 18, 21], ![12, 108, 444, 444, 516], 13089970/10^8, 375738859/10^8⟩
theorem cell1663_ok : cell1663.linearCheck = true ∨ cell1663.check = true :=
  Or.inl (by decide +kernel)

def cell1664 : QuadraticCell :=
  ⟨24, ![0, 4, 18, 19, 20], ![12, 108, 444, 468, 492], 13089970/10^8, 386772886/10^8⟩
theorem cell1664_ok : cell1664.linearCheck = true ∨ cell1664.check = true :=
  Or.inl (by decide +kernel)

def cell1665 : QuadraticCell :=
  ⟨24, ![0, 4, 18, 19, 21], ![12, 108, 444, 468, 516], 13089970/10^8, 396326226/10^8⟩
theorem cell1665_ok : cell1665.linearCheck = true ∨ cell1665.check = true :=
  Or.inl (by decide +kernel)

def cell1666 : QuadraticCell :=
  ⟨24, ![0, 4, 19, 19, 20], ![12, 108, 468, 468, 492], 13089970/10^8, 407026603/10^8⟩
theorem cell1666_ok : cell1666.linearCheck = true ∨ cell1666.check = true :=
  Or.inl (by decide +kernel)

def cell1667 : QuadraticCell :=
  ⟨24, ![0, 4, 19, 19, 21], ![12, 108, 468, 468, 516], 13089970/10^8, 417531114/10^8⟩
theorem cell1667_ok : cell1667.linearCheck = true ∨ cell1667.check = true :=
  Or.inl (by decide +kernel)

def cell1668 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 5, 17], ![12, 132, 132, 132, 420], 13089970/10^8, 308873286/10^8⟩
theorem cell1668_ok : cell1668.linearCheck = true ∨ cell1668.check = true :=
  Or.inr (by decide +kernel)

def cell1669 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 10], ![12, 132, 132, 156, 252], 13089970/10^8, 368759920/10^8⟩
theorem cell1669_ok : cell1669.linearCheck = true ∨ cell1669.check = true :=
  Or.inl (by decide +kernel)

def cell1670 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 11], ![12, 132, 132, 156, 276], 13089970/10^8, 342721728/10^8⟩
theorem cell1670_ok : cell1670.linearCheck = true ∨ cell1670.check = true :=
  Or.inl (by decide +kernel)

def cell1671 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 12], ![12, 132, 132, 156, 300], 13089970/10^8, 318194213/10^8⟩
theorem cell1671_ok : cell1671.linearCheck = true ∨ cell1671.check = true :=
  Or.inl (by decide +kernel)

def cell1672 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 13], ![12, 132, 132, 156, 324], 13089970/10^8, 297416758/10^8⟩
theorem cell1672_ok : cell1672.linearCheck = true ∨ cell1672.check = true :=
  Or.inr (by decide +kernel)

def cell1673 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 18], ![12, 132, 132, 156, 444], 13089970/10^8, 308873286/10^8⟩
theorem cell1673_ok : cell1673.linearCheck = true ∨ cell1673.check = true :=
  Or.inr (by decide +kernel)

def cell1674 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 6, 19], ![12, 132, 132, 156, 468], 13089970/10^8, 332114036/10^8⟩
theorem cell1674_ok : cell1674.linearCheck = true ∨ cell1674.check = true :=
  Or.inl (by decide +kernel)

def cell1675 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 7, 10], ![12, 132, 132, 180, 252], 13089970/10^8, 354838656/10^8⟩
theorem cell1675_ok : cell1675.linearCheck = true ∨ cell1675.check = true :=
  Or.inl (by decide +kernel)

def cell1676 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 7, 11], ![12, 132, 132, 180, 276], 13089970/10^8, 328734329/10^8⟩
theorem cell1676_ok : cell1676.linearCheck = true ∨ cell1676.check = true :=
  Or.inl (by decide +kernel)

def cell1677 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 7, 12], ![12, 132, 132, 180, 300], 13089970/10^8, 303658353/10^8⟩
theorem cell1677_ok : cell1677.linearCheck = true ∨ cell1677.check = true :=
  Or.inr (by decide +kernel)

def cell1678 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 8, 10], ![12, 132, 132, 204, 252], 13089970/10^8, 336729744/10^8⟩
theorem cell1678_ok : cell1678.linearCheck = true ∨ cell1678.check = true :=
  Or.inl (by decide +kernel)

def cell1679 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 8, 11], ![12, 132, 132, 204, 276], 13089970/10^8, 310654907/10^8⟩
theorem cell1679_ok : cell1679.linearCheck = true ∨ cell1679.check = true :=
  Or.inl (by decide +kernel)

def cell1680 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 8, 21], ![12, 132, 132, 204, 516], 13089970/10^8, 334966319/10^8⟩
theorem cell1680_ok : cell1680.linearCheck = true ∨ cell1680.check = true :=
  Or.inl (by decide +kernel)

def cell1681 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 9, 10], ![12, 132, 132, 228, 252], 13089970/10^8, 315066158/10^8⟩
theorem cell1681_ok : cell1681.linearCheck = true ∨ cell1681.check = true :=
  Or.inl (by decide +kernel)

def cell1682 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 10, 14], ![12, 132, 132, 252, 348], 13089970/10^8, 196177276/10^8⟩
theorem cell1682_ok : cell1682.linearCheck = true ∨ cell1682.check = true :=
  Or.inr (by decide +kernel)

def cell1683 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 10, 15], ![12, 132, 132, 252, 372], 13089970/10^8, 184865817/10^8⟩
theorem cell1683_ok : cell1683.linearCheck = true ∨ cell1683.check = true :=
  Or.inr (by decide +kernel)

def cell1684 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 10, 16], ![12, 132, 132, 252, 396], 13089970/10^8, 183484790/10^8⟩
theorem cell1684_ok : cell1684.linearCheck = true ∨ cell1684.check = true :=
  Or.inr (by decide +kernel)

def cell1685 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 10, 17], ![12, 132, 132, 252, 420], 13089970/10^8, 192338462/10^8⟩
theorem cell1685_ok : cell1685.linearCheck = true ∨ cell1685.check = true :=
  Or.inr (by decide +kernel)

def cell1686 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 13], ![12, 132, 132, 276, 324], 13089970/10^8, 189155211/10^8⟩
theorem cell1686_ok : cell1686.linearCheck = true ∨ cell1686.check = true :=
  Or.inr (by decide +kernel)

def cell1687 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 14], ![12, 132, 132, 276, 348], 13089970/10^8, 170075225/10^8⟩
theorem cell1687_ok : cell1687.linearCheck = true ∨ cell1687.check = true :=
  Or.inl (by decide +kernel)

def cell1688 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 15], ![12, 132, 132, 276, 372], 13089970/10^8, 159050031/10^8⟩
theorem cell1688_ok : cell1688.linearCheck = true ∨ cell1688.check = true :=
  Or.inl (by decide +kernel)

def cell1689 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 16], ![12, 132, 132, 276, 396], 13089970/10^8, 158559049/10^8⟩
theorem cell1689_ok : cell1689.linearCheck = true ∨ cell1689.check = true :=
  Or.inl (by decide +kernel)

def cell1690 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 17], ![12, 132, 132, 276, 420], 13089970/10^8, 168725778/10^8⟩
theorem cell1690_ok : cell1690.linearCheck = true ∨ cell1690.check = true :=
  Or.inl (by decide +kernel)

def cell1691 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 11, 18], ![12, 132, 132, 276, 444], 13089970/10^8, 187222869/10^8⟩
theorem cell1691_ok : cell1691.linearCheck = true ∨ cell1691.check = true :=
  Or.inr (by decide +kernel)

def cell1692 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 12], ![12, 132, 132, 300, 300], 13089970/10^8, 187188111/10^8⟩
theorem cell1692_ok : cell1692.linearCheck = true ∨ cell1692.check = true :=
  Or.inr (by decide +kernel)

def cell1693 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 13], ![12, 132, 132, 300, 324], 13089970/10^8, 163534269/10^8⟩
theorem cell1693_ok : cell1693.linearCheck = true ∨ cell1693.check = true :=
  Or.inl (by decide +kernel)

def cell1694 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 14], ![12, 132, 132, 300, 348], 13089970/10^8, 145154089/10^8⟩
theorem cell1694_ok : cell1694.linearCheck = true ∨ cell1694.check = true :=
  Or.inl (by decide +kernel)

def cell1695 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 15], ![12, 132, 132, 300, 372], 13089970/10^8, 135664302/10^8⟩
theorem cell1695_ok : cell1695.linearCheck = true ∨ cell1695.check = true :=
  Or.inl (by decide +kernel)

def cell1696 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 16], ![12, 132, 132, 300, 396], 13089970/10^8, 137587594/10^8⟩
theorem cell1696_ok : cell1696.linearCheck = true ∨ cell1696.check = true :=
  Or.inl (by decide +kernel)

def cell1697 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 17], ![12, 132, 132, 300, 420], 13089970/10^8, 150367962/10^8⟩
theorem cell1697_ok : cell1697.linearCheck = true ∨ cell1697.check = true :=
  Or.inl (by decide +kernel)

def cell1698 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 12, 18], ![12, 132, 132, 300, 444], 13089970/10^8, 170864093/10^8⟩
theorem cell1698_ok : cell1698.linearCheck = true ∨ cell1698.check = true :=
  Or.inl (by decide +kernel)

def cell1699 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 13], ![12, 132, 132, 324, 324], 13089970/10^8, 140749751/10^8⟩
theorem cell1699_ok : cell1699.linearCheck = true ∨ cell1699.check = true :=
  Or.inl (by decide +kernel)

def cell1700 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 14], ![12, 132, 132, 324, 348], 13089970/10^8, 124311182/10^8⟩
theorem cell1700_ok : cell1700.linearCheck = true ∨ cell1700.check = true :=
  Or.inl (by decide +kernel)

def cell1701 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 15], ![12, 132, 132, 324, 372], 13089970/10^8, 118189370/10^8⟩
theorem cell1701_ok : cell1701.linearCheck = true ∨ cell1701.check = true :=
  Or.inl (by decide +kernel)

def cell1702 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 16], ![12, 132, 132, 324, 396], 13089970/10^8, 124330341/10^8⟩
theorem cell1702_ok : cell1702.linearCheck = true ∨ cell1702.check = true :=
  Or.inl (by decide +kernel)

def cell1703 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 17], ![12, 132, 132, 324, 420], 13089970/10^8, 140782438/10^8⟩
theorem cell1703_ok : cell1703.linearCheck = true ∨ cell1703.check = true :=
  Or.inl (by decide +kernel)

def cell1704 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 18], ![12, 132, 132, 324, 444], 13089970/10^8, 163574054/10^8⟩
theorem cell1704_ok : cell1704.linearCheck = true ∨ cell1704.check = true :=
  Or.inl (by decide +kernel)

def cell1705 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 13, 19], ![12, 132, 132, 324, 468], 13089970/10^8, 189197339/10^8⟩
theorem cell1705_ok : cell1705.linearCheck = true ∨ cell1705.check = true :=
  Or.inr (by decide +kernel)

def cell1706 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 14, 16], ![12, 132, 132, 348, 396], 13089970/10^8, 122313805/10^8⟩
theorem cell1706_ok : cell1706.linearCheck = true ∨ cell1706.check = true :=
  Or.inl (by decide +kernel)

def cell1707 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 14, 17], ![12, 132, 132, 348, 420], 13089970/10^8, 142429251/10^8⟩
theorem cell1707_ok : cell1707.linearCheck = true ∨ cell1707.check = true :=
  Or.inl (by decide +kernel)

def cell1708 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 14, 18], ![12, 132, 132, 348, 444], 13089970/10^8, 167045956/10^8⟩
theorem cell1708_ok : cell1708.linearCheck = true ∨ cell1708.check = true :=
  Or.inl (by decide +kernel)

def cell1709 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 15, 16], ![12, 132, 132, 372, 396], 13089970/10^8, 132182227/10^8⟩
theorem cell1709_ok : cell1709.linearCheck = true ∨ cell1709.check = true :=
  Or.inl (by decide +kernel)

def cell1710 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 15, 17], ![12, 132, 132, 372, 420], 13089970/10^8, 154848086/10^8⟩
theorem cell1710_ok : cell1710.linearCheck = true ∨ cell1710.check = true :=
  Or.inl (by decide +kernel)

def cell1711 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 15, 18], ![12, 132, 132, 372, 444], 13089970/10^8, 180443766/10^8⟩
theorem cell1711_ok : cell1711.linearCheck = true ∨ cell1711.check = true :=
  Or.inr (by decide +kernel)

def cell1712 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 16, 16], ![12, 132, 132, 396, 396], 13089970/10^8, 151067215/10^8⟩
theorem cell1712_ok : cell1712.linearCheck = true ∨ cell1712.check = true :=
  Or.inl (by decide +kernel)

def cell1713 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 16, 17], ![12, 132, 132, 396, 420], 13089970/10^8, 175053183/10^8⟩
theorem cell1713_ok : cell1713.linearCheck = true ∨ cell1713.check = true :=
  Or.inl (by decide +kernel)

def cell1714 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 16, 23], ![12, 132, 132, 396, 564], 13089970/10^8, 305095129/10^8⟩
theorem cell1714_ok : cell1714.linearCheck = true ∨ cell1714.check = true :=
  Or.inr (by decide +kernel)

def cell1715 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 17, 22], ![12, 132, 132, 420, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1715_ok : cell1715.linearCheck = true ∨ cell1715.check = true :=
  Or.inl (by decide +kernel)

def cell1716 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 17, 23], ![12, 132, 132, 420, 564], 13089970/10^8, 326746409/10^8⟩
theorem cell1716_ok : cell1716.linearCheck = true ∨ cell1716.check = true :=
  Or.inl (by decide +kernel)

def cell1717 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 18, 21], ![12, 132, 132, 444, 516], 13089970/10^8, 321756951/10^8⟩
theorem cell1717_ok : cell1717.linearCheck = true ∨ cell1717.check = true :=
  Or.inl (by decide +kernel)

def cell1718 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 19, 20], ![12, 132, 132, 468, 492], 13089970/10^8, 326804550/10^8⟩
theorem cell1718_ok : cell1718.linearCheck = true ∨ cell1718.check = true :=
  Or.inl (by decide +kernel)

def cell1719 : QuadraticCell :=
  ⟨24, ![0, 5, 5, 19, 21], ![12, 132, 132, 468, 516], 13089970/10^8, 347737617/10^8⟩
theorem cell1719_ok : cell1719.linearCheck = true ∨ cell1719.check = true :=
  Or.inl (by decide +kernel)

def cell1720 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 6, 10], ![12, 132, 156, 156, 252], 13089970/10^8, 361123344/10^8⟩
theorem cell1720_ok : cell1720.linearCheck = true ∨ cell1720.check = true :=
  Or.inl (by decide +kernel)

def cell1721 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 6, 11], ![12, 132, 156, 156, 276], 13089970/10^8, 335018112/10^8⟩
theorem cell1721_ok : cell1721.linearCheck = true ∨ cell1721.check = true :=
  Or.inl (by decide +kernel)

def cell1722 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 6, 12], ![12, 132, 156, 156, 300], 13089970/10^8, 309881444/10^8⟩
theorem cell1722_ok : cell1722.linearCheck = true ∨ cell1722.check = true :=
  Or.inr (by decide +kernel)

def cell1723 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 6, 19], ![12, 132, 156, 156, 468], 13089970/10^8, 312896622/10^8⟩
theorem cell1723_ok : cell1723.linearCheck = true ∨ cell1723.check = true :=
  Or.inl (by decide +kernel)

def cell1724 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 7, 10], ![12, 132, 156, 180, 252], 13089970/10^8, 348788170/10^8⟩
theorem cell1724_ok : cell1724.linearCheck = true ∨ cell1724.check = true :=
  Or.inl (by decide +kernel)

def cell1725 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 7, 11], ![12, 132, 156, 180, 276], 13089970/10^8, 322740974/10^8⟩
theorem cell1725_ok : cell1725.linearCheck = true ∨ cell1725.check = true :=
  Or.inl (by decide +kernel)

def cell1726 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 8, 8], ![12, 132, 156, 204, 204], 13089970/10^8, 378019344/10^8⟩
theorem cell1726_ok : cell1726.linearCheck = true ∨ cell1726.check = true :=
  Or.inl (by decide +kernel)

def cell1727 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 8, 9], ![12, 132, 156, 204, 228], 13089970/10^8, 356458496/10^8⟩
theorem cell1727_ok : cell1727.linearCheck = true ∨ cell1727.check = true :=
  Or.inl (by decide +kernel)

def cell1728 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 8, 10], ![12, 132, 156, 204, 252], 13089970/10^8, 332129493/10^8⟩
theorem cell1728_ok : cell1728.linearCheck = true ∨ cell1728.check = true :=
  Or.inl (by decide +kernel)

def cell1729 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 8, 11], ![12, 132, 156, 204, 276], 13089970/10^8, 306238979/10^8⟩
theorem cell1729_ok : cell1729.linearCheck = true ∨ cell1729.check = true :=
  Or.inr (by decide +kernel)

def cell1730 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 8, 21], ![12, 132, 156, 204, 516], 13089970/10^8, 316480268/10^8⟩
theorem cell1730_ok : cell1730.linearCheck = true ∨ cell1730.check = true :=
  Or.inl (by decide +kernel)

def cell1731 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 9, 9], ![12, 132, 156, 228, 228], 13089970/10^8, 335543829/10^8⟩
theorem cell1731_ok : cell1731.linearCheck = true ∨ cell1731.check = true :=
  Or.inl (by decide +kernel)

def cell1732 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 9, 10], ![12, 132, 156, 228, 252], 13089970/10^8, 311694605/10^8⟩
theorem cell1732_ok : cell1732.linearCheck = true ∨ cell1732.check = true :=
  Or.inl (by decide +kernel)

def cell1733 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 9, 16], ![12, 132, 156, 228, 396], 13089970/10^8, 197452916/10^8⟩
theorem cell1733_ok : cell1733.linearCheck = true ∨ cell1733.check = true :=
  Or.inr (by decide +kernel)

def cell1734 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 10, 14], ![12, 132, 156, 252, 348], 13089970/10^8, 190715406/10^8⟩
theorem cell1734_ok : cell1734.linearCheck = true ∨ cell1734.check = true :=
  Or.inr (by decide +kernel)

def cell1735 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 10, 15], ![12, 132, 156, 252, 372], 13089970/10^8, 176347526/10^8⟩
theorem cell1735_ok : cell1735.linearCheck = true ∨ cell1735.check = true :=
  Or.inl (by decide +kernel)

def cell1736 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 10, 16], ![12, 132, 156, 252, 396], 13089970/10^8, 171491643/10^8⟩
theorem cell1736_ok : cell1736.linearCheck = true ∨ cell1736.check = true :=
  Or.inl (by decide +kernel)

def cell1737 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 10, 17], ![12, 132, 156, 252, 420], 13089970/10^8, 177257651/10^8⟩
theorem cell1737_ok : cell1737.linearCheck = true ∨ cell1737.check = true :=
  Or.inl (by decide +kernel)

def cell1738 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 10, 23], ![12, 132, 156, 252, 564], 13089970/10^8, 313615359/10^8⟩
theorem cell1738_ok : cell1738.linearCheck = true ∨ cell1738.check = true :=
  Or.inl (by decide +kernel)

def cell1739 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 13], ![12, 132, 156, 276, 324], 13089970/10^8, 186281459/10^8⟩
theorem cell1739_ok : cell1739.linearCheck = true ∨ cell1739.check = true :=
  Or.inr (by decide +kernel)

def cell1740 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 14], ![12, 132, 156, 276, 348], 13089970/10^8, 164818648/10^8⟩
theorem cell1740_ok : cell1740.linearCheck = true ∨ cell1740.check = true :=
  Or.inl (by decide +kernel)

def cell1741 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 15], ![12, 132, 156, 276, 372], 13089970/10^8, 150242317/10^8⟩
theorem cell1741_ok : cell1741.linearCheck = true ∨ cell1741.check = true :=
  Or.inl (by decide +kernel)

def cell1742 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 16], ![12, 132, 156, 276, 396], 13089970/10^8, 145727312/10^8⟩
theorem cell1742_ok : cell1742.linearCheck = true ∨ cell1742.check = true :=
  Or.inl (by decide +kernel)

def cell1743 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 17], ![12, 132, 156, 276, 420], 13089970/10^8, 152470786/10^8⟩
theorem cell1743_ok : cell1743.linearCheck = true ∨ cell1743.check = true :=
  Or.inl (by decide +kernel)

def cell1744 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 11, 18], ![12, 132, 156, 276, 444], 13089970/10^8, 168725778/10^8⟩
theorem cell1744_ok : cell1744.linearCheck = true ∨ cell1744.check = true :=
  Or.inl (by decide +kernel)

def cell1745 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 12, 12], ![12, 132, 156, 300, 300], 13089970/10^8, 185238329/10^8⟩
theorem cell1745_ok : cell1745.linearCheck = true ∨ cell1745.check = true :=
  Or.inr (by decide +kernel)

def cell1746 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 12, 13], ![12, 132, 156, 300, 324], 13089970/10^8, 160201577/10^8⟩
theorem cell1746_ok : cell1746.linearCheck = true ∨ cell1746.check = true :=
  Or.inl (by decide +kernel)

def cell1747 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 12, 18], ![12, 132, 156, 300, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell1747_ok : cell1747.linearCheck = true ∨ cell1747.check = true :=
  Or.inl (by decide +kernel)

def cell1748 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 12, 19], ![12, 132, 156, 300, 468], 13089970/10^8, 174164177/10^8⟩
theorem cell1748_ok : cell1748.linearCheck = true ∨ cell1748.check = true :=
  Or.inl (by decide +kernel)

def cell1749 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 13, 13], ![12, 132, 156, 324, 324], 13089970/10^8, 135568502/10^8⟩
theorem cell1749_ok : cell1749.linearCheck = true ∨ cell1749.check = true :=
  Or.inl (by decide +kernel)

def cell1750 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 13, 18], ![12, 132, 156, 324, 444], 13089970/10^8, 140782438/10^8⟩
theorem cell1750_ok : cell1750.linearCheck = true ∨ cell1750.check = true :=
  Or.inl (by decide +kernel)

def cell1751 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 13, 19], ![12, 132, 156, 324, 468], 13089970/10^8, 165958825/10^8⟩
theorem cell1751_ok : cell1751.linearCheck = true ∨ cell1751.check = true :=
  Or.inl (by decide +kernel)

def cell1752 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 13, 20], ![12, 132, 156, 324, 492], 13089970/10^8, 192061216/10^8⟩
theorem cell1752_ok : cell1752.linearCheck = true ∨ cell1752.check = true :=
  Or.inr (by decide +kernel)

def cell1753 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 14, 18], ![12, 132, 156, 348, 444], 13089970/10^8, 142429251/10^8⟩
theorem cell1753_ok : cell1753.linearCheck = true ∨ cell1753.check = true :=
  Or.inl (by decide +kernel)

def cell1754 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 14, 19], ![12, 132, 156, 348, 468], 13089970/10^8, 168408699/10^8⟩
theorem cell1754_ok : cell1754.linearCheck = true ∨ cell1754.check = true :=
  Or.inl (by decide +kernel)

def cell1755 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 15, 18], ![12, 132, 156, 372, 444], 13089970/10^8, 154848086/10^8⟩
theorem cell1755_ok : cell1755.linearCheck = true ∨ cell1755.check = true :=
  Or.inl (by decide +kernel)

def cell1756 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 15, 19], ![12, 132, 156, 372, 468], 13089970/10^8, 180927642/10^8⟩
theorem cell1756_ok : cell1756.linearCheck = true ∨ cell1756.check = true :=
  Or.inr (by decide +kernel)

def cell1757 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 16, 18], ![12, 132, 156, 396, 444], 13089970/10^8, 175053183/10^8⟩
theorem cell1757_ok : cell1757.linearCheck = true ∨ cell1757.check = true :=
  Or.inl (by decide +kernel)

def cell1758 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 18, 22], ![12, 132, 156, 444, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1758_ok : cell1758.linearCheck = true ∨ cell1758.check = true :=
  Or.inl (by decide +kernel)

def cell1759 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 18, 23], ![12, 132, 156, 444, 564], 13089970/10^8, 326746409/10^8⟩
theorem cell1759_ok : cell1759.linearCheck = true ∨ cell1759.check = true :=
  Or.inl (by decide +kernel)

def cell1760 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 19, 21], ![12, 132, 156, 468, 516], 13089970/10^8, 322028562/10^8⟩
theorem cell1760_ok : cell1760.linearCheck = true ∨ cell1760.check = true :=
  Or.inl (by decide +kernel)

def cell1761 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 19, 22], ![12, 132, 156, 468, 540], 13089970/10^8, 339527131/10^8⟩
theorem cell1761_ok : cell1761.linearCheck = true ∨ cell1761.check = true :=
  Or.inl (by decide +kernel)

def cell1762 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 20, 20], ![12, 132, 156, 492, 492], 13089970/10^8, 325190659/10^8⟩
theorem cell1762_ok : cell1762.linearCheck = true ∨ cell1762.check = true :=
  Or.inl (by decide +kernel)

def cell1763 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 20, 21], ![12, 132, 156, 492, 516], 13089970/10^8, 346730390/10^8⟩
theorem cell1763_ok : cell1763.linearCheck = true ∨ cell1763.check = true :=
  Or.inl (by decide +kernel)

def cell1764 : QuadraticCell :=
  ⟨24, ![0, 5, 6, 21, 21], ![12, 132, 156, 516, 516], 13089970/10^8, 368860310/10^8⟩
theorem cell1764_ok : cell1764.linearCheck = true ∨ cell1764.check = true :=
  Or.inl (by decide +kernel)

def cell1765 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 7, 10], ![12, 132, 180, 180, 252], 13089970/10^8, 338022591/10^8⟩
theorem cell1765_ok : cell1765.linearCheck = true ∨ cell1765.check = true :=
  Or.inl (by decide +kernel)

def cell1766 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 7, 11], ![12, 132, 180, 180, 276], 13089970/10^8, 312168712/10^8⟩
theorem cell1766_ok : cell1766.linearCheck = true ∨ cell1766.check = true :=
  Or.inl (by decide +kernel)

def cell1767 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 8, 8], ![12, 132, 180, 204, 204], 13089970/10^8, 366983797/10^8⟩
theorem cell1767_ok : cell1767.linearCheck = true ∨ cell1767.check = true :=
  Or.inl (by decide +kernel)

def cell1768 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 8, 9], ![12, 132, 180, 204, 228], 13089970/10^8, 346441202/10^8⟩
theorem cell1768_ok : cell1768.linearCheck = true ∨ cell1768.check = true :=
  Or.inl (by decide +kernel)

def cell1769 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 8, 10], ![12, 132, 180, 204, 252], 13089970/10^8, 322850755/10^8⟩
theorem cell1769_ok : cell1769.linearCheck = true ∨ cell1769.check = true :=
  Or.inl (by decide +kernel)

def cell1770 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 9, 9], ![12, 132, 180, 228, 228], 13089970/10^8, 326693850/10^8⟩
theorem cell1770_ok : cell1770.linearCheck = true ∨ cell1770.check = true :=
  Or.inl (by decide +kernel)

def cell1771 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 9, 15], ![12, 132, 180, 228, 372], 13089970/10^8, 189155211/10^8⟩
theorem cell1771_ok : cell1771.linearCheck = true ∨ cell1771.check = true :=
  Or.inr (by decide +kernel)

def cell1772 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 9, 16], ![12, 132, 180, 228, 396], 13089970/10^8, 182007869/10^8⟩
theorem cell1772_ok : cell1772.linearCheck = true ∨ cell1772.check = true :=
  Or.inr (by decide +kernel)

def cell1773 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 9, 17], ![12, 132, 180, 228, 420], 13089970/10^8, 185230001/10^8⟩
theorem cell1773_ok : cell1773.linearCheck = true ∨ cell1773.check = true :=
  Or.inr (by decide +kernel)

def cell1774 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 10, 14], ![12, 132, 180, 252, 348], 13089970/10^8, 181990623/10^8⟩
theorem cell1774_ok : cell1774.linearCheck = true ∨ cell1774.check = true :=
  Or.inr (by decide +kernel)

def cell1775 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 10, 15], ![12, 132, 180, 252, 372], 13089970/10^8, 164818648/10^8⟩
theorem cell1775_ok : cell1775.linearCheck = true ∨ cell1775.check = true :=
  Or.inl (by decide +kernel)

def cell1776 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 10, 16], ![12, 132, 180, 252, 396], 13089970/10^8, 156564228/10^8⟩
theorem cell1776_ok : cell1776.linearCheck = true ∨ cell1776.check = true :=
  Or.inl (by decide +kernel)

def cell1777 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 10, 17], ![12, 132, 180, 252, 420], 13089970/10^8, 159194487/10^8⟩
theorem cell1777_ok : cell1777.linearCheck = true ∨ cell1777.check = true :=
  Or.inl (by decide +kernel)

def cell1778 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 10, 18], ![12, 132, 180, 252, 444], 13089970/10^8, 172046997/10^8⟩
theorem cell1778_ok : cell1778.linearCheck = true ∨ cell1778.check = true :=
  Or.inl (by decide +kernel)

def cell1779 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 13], ![12, 132, 180, 276, 324], 13089970/10^8, 180231095/10^8⟩
theorem cell1779_ok : cell1779.linearCheck = true ∨ cell1779.check = true :=
  Or.inr (by decide +kernel)

def cell1780 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 14], ![12, 132, 180, 276, 348], 13089970/10^8, 156827583/10^8⟩
theorem cell1780_ok : cell1780.linearCheck = true ∨ cell1780.check = true :=
  Or.inl (by decide +kernel)

def cell1781 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 15], ![12, 132, 180, 276, 372], 13089970/10^8, 138999908/10^8⟩
theorem cell1781_ok : cell1781.linearCheck = true ∨ cell1781.check = true :=
  Or.inl (by decide +kernel)

def cell1782 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 16], ![12, 132, 180, 276, 396], 13089970/10^8, 130464198/10^8⟩
theorem cell1782_ok : cell1782.linearCheck = true ∨ cell1782.check = true :=
  Or.inl (by decide +kernel)

def cell1783 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 17], ![12, 132, 180, 276, 420], 13089970/10^8, 133609258/10^8⟩
theorem cell1783_ok : cell1783.linearCheck = true ∨ cell1783.check = true :=
  Or.inl (by decide +kernel)

def cell1784 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 18], ![12, 132, 180, 276, 444], 13089970/10^8, 147499005/10^8⟩
theorem cell1784_ok : cell1784.linearCheck = true ∨ cell1784.check = true :=
  Or.inl (by decide +kernel)

def cell1785 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 11, 19], ![12, 132, 180, 276, 468], 13089970/10^8, 168725778/10^8⟩
theorem cell1785_ok : cell1785.linearCheck = true ∨ cell1785.check = true :=
  Or.inl (by decide +kernel)

def cell1786 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 12, 12], ![12, 132, 180, 300, 300], 13089970/10^8, 180134578/10^8⟩
theorem cell1786_ok : cell1786.linearCheck = true ∨ cell1786.check = true :=
  Or.inr (by decide +kernel)

def cell1787 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 12, 13], ![12, 132, 180, 300, 324], 13089970/10^8, 154271750/10^8⟩
theorem cell1787_ok : cell1787.linearCheck = true ∨ cell1787.check = true :=
  Or.inl (by decide +kernel)

def cell1788 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 12, 18], ![12, 132, 180, 300, 444], 13089970/10^8, 127478838/10^8⟩
theorem cell1788_ok : cell1788.linearCheck = true ∨ cell1788.check = true :=
  Or.inl (by decide +kernel)

def cell1789 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 12, 19], ![12, 132, 180, 300, 468], 13089970/10^8, 150367962/10^8⟩
theorem cell1789_ok : cell1789.linearCheck = true ∨ cell1789.check = true :=
  Or.inl (by decide +kernel)

def cell1790 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 12, 20], ![12, 132, 180, 300, 492], 13089970/10^8, 176045278/10^8⟩
theorem cell1790_ok : cell1790.linearCheck = true ∨ cell1790.check = true :=
  Or.inl (by decide +kernel)

def cell1791 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 13, 13], ![12, 132, 180, 324, 324], 13089970/10^8, 128506989/10^8⟩
theorem cell1791_ok : cell1791.linearCheck = true ∨ cell1791.check = true :=
  Or.inl (by decide +kernel)

def cell1792 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 13, 18], ![12, 132, 180, 324, 444], 13089970/10^8, 116017348/10^8⟩
theorem cell1792_ok : cell1792.linearCheck = true ∨ cell1792.check = true :=
  Or.inl (by decide +kernel)

def cell1793 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 13, 19], ![12, 132, 180, 324, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell1793_ok : cell1793.linearCheck = true ∨ cell1793.check = true :=
  Or.inl (by decide +kernel)

def cell1794 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 13, 20], ![12, 132, 180, 324, 492], 13089970/10^8, 166878246/10^8⟩
theorem cell1794_ok : cell1794.linearCheck = true ∨ cell1794.check = true :=
  Or.inl (by decide +kernel)

def cell1795 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 13, 21], ![12, 132, 180, 324, 516], 13089970/10^8, 192350846/10^8⟩
theorem cell1795_ok : cell1795.linearCheck = true ∨ cell1795.check = true :=
  Or.inr (by decide +kernel)

def cell1796 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 14, 18], ![12, 132, 180, 348, 444], 13089970/10^8, 116506051/10^8⟩
theorem cell1796_ok : cell1796.linearCheck = true ∨ cell1796.check = true :=
  Or.inl (by decide +kernel)

def cell1797 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 14, 19], ![12, 132, 180, 348, 468], 13089970/10^8, 142429251/10^8⟩
theorem cell1797_ok : cell1797.linearCheck = true ∨ cell1797.check = true :=
  Or.inl (by decide +kernel)

def cell1798 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 14, 20], ![12, 132, 180, 348, 492], 13089970/10^8, 168269859/10^8⟩
theorem cell1798_ok : cell1798.linearCheck = true ∨ cell1798.check = true :=
  Or.inl (by decide +kernel)

def cell1799 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 14, 21], ![12, 132, 180, 348, 516], 13089970/10^8, 192646003/10^8⟩
theorem cell1799_ok : cell1799.linearCheck = true ∨ cell1799.check = true :=
  Or.inr (by decide +kernel)

def cell1800 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 15, 18], ![12, 132, 180, 372, 444], 13089970/10^8, 128778937/10^8⟩
theorem cell1800_ok : cell1800.linearCheck = true ∨ cell1800.check = true :=
  Or.inl (by decide +kernel)

def cell1801 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 15, 19], ![12, 132, 180, 372, 468], 13089970/10^8, 154848086/10^8⟩
theorem cell1801_ok : cell1801.linearCheck = true ∨ cell1801.check = true :=
  Or.inl (by decide +kernel)

def cell1802 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 15, 20], ![12, 132, 180, 372, 492], 13089970/10^8, 179887036/10^8⟩
theorem cell1802_ok : cell1802.linearCheck = true ∨ cell1802.check = true :=
  Or.inr (by decide +kernel)

def cell1803 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 16, 18], ![12, 132, 180, 396, 444], 13089970/10^8, 149284757/10^8⟩
theorem cell1803_ok : cell1803.linearCheck = true ∨ cell1803.check = true :=
  Or.inl (by decide +kernel)

def cell1804 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 16, 19], ![12, 132, 180, 396, 468], 13089970/10^8, 175053183/10^8⟩
theorem cell1804_ok : cell1804.linearCheck = true ∨ cell1804.check = true :=
  Or.inl (by decide +kernel)

def cell1805 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 17, 18], ![12, 132, 180, 420, 444], 13089970/10^8, 174042682/10^8⟩
theorem cell1805_ok : cell1805.linearCheck = true ∨ cell1805.check = true :=
  Or.inl (by decide +kernel)

def cell1806 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 19, 22], ![12, 132, 180, 468, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1806_ok : cell1806.linearCheck = true ∨ cell1806.check = true :=
  Or.inl (by decide +kernel)

def cell1807 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 20, 21], ![12, 132, 180, 492, 516], 13089970/10^8, 320668128/10^8⟩
theorem cell1807_ok : cell1807.linearCheck = true ∨ cell1807.check = true :=
  Or.inl (by decide +kernel)

def cell1808 : QuadraticCell :=
  ⟨24, ![0, 5, 7, 21, 21], ![12, 132, 180, 516, 516], 13089970/10^8, 342758879/10^8⟩
theorem cell1808_ok : cell1808.linearCheck = true ∨ cell1808.check = true :=
  Or.inl (by decide +kernel)

def cell1809 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 8, 10], ![12, 132, 204, 204, 252], 13089970/10^8, 309142223/10^8⟩
theorem cell1809_ok : cell1809.linearCheck = true ∨ cell1809.check = true :=
  Or.inr (by decide +kernel)

def cell1810 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 8, 15], ![12, 132, 204, 204, 372], 13089970/10^8, 193801398/10^8⟩
theorem cell1810_ok : cell1810.linearCheck = true ∨ cell1810.check = true :=
  Or.inr (by decide +kernel)

def cell1811 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 8, 16], ![12, 132, 204, 204, 396], 13089970/10^8, 185950077/10^8⟩
theorem cell1811_ok : cell1811.linearCheck = true ∨ cell1811.check = true :=
  Or.inr (by decide +kernel)

def cell1812 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 8, 17], ![12, 132, 204, 204, 420], 13089970/10^8, 188357214/10^8⟩
theorem cell1812_ok : cell1812.linearCheck = true ∨ cell1812.check = true :=
  Or.inr (by decide +kernel)

def cell1813 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 9, 14], ![12, 132, 204, 228, 348], 13089970/10^8, 191673403/10^8⟩
theorem cell1813_ok : cell1813.linearCheck = true ∨ cell1813.check = true :=
  Or.inr (by decide +kernel)

def cell1814 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 9, 15], ![12, 132, 204, 228, 372], 13089970/10^8, 173429438/10^8⟩
theorem cell1814_ok : cell1814.linearCheck = true ∨ cell1814.check = true :=
  Or.inl (by decide +kernel)

def cell1815 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 9, 16], ![12, 132, 204, 228, 396], 13089970/10^8, 163534269/10^8⟩
theorem cell1815_ok : cell1815.linearCheck = true ∨ cell1815.check = true :=
  Or.inl (by decide +kernel)

def cell1816 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 9, 17], ![12, 132, 204, 228, 420], 13089970/10^8, 164204089/10^8⟩
theorem cell1816_ok : cell1816.linearCheck = true ∨ cell1816.check = true :=
  Or.inl (by decide +kernel)

def cell1817 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 9, 18], ![12, 132, 204, 228, 444], 13089970/10^8, 175275174/10^8⟩
theorem cell1817_ok : cell1817.linearCheck = true ∨ cell1817.check = true :=
  Or.inl (by decide +kernel)

def cell1818 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 10, 14], ![12, 132, 204, 252, 348], 13089970/10^8, 170152252/10^8⟩
theorem cell1818_ok : cell1818.linearCheck = true ∨ cell1818.check = true :=
  Or.inl (by decide +kernel)

def cell1819 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 10, 15], ![12, 132, 204, 252, 372], 13089970/10^8, 150477995/10^8⟩
theorem cell1819_ok : cell1819.linearCheck = true ∨ cell1819.check = true :=
  Or.inl (by decide +kernel)

def cell1820 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 10, 18], ![12, 132, 204, 252, 444], 13089970/10^8, 149174389/10^8⟩
theorem cell1820_ok : cell1820.linearCheck = true ∨ cell1820.check = true :=
  Or.inl (by decide +kernel)

def cell1821 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 10, 19], ![12, 132, 204, 252, 468], 13089970/10^8, 168316335/10^8⟩
theorem cell1821_ok : cell1821.linearCheck = true ∨ cell1821.check = true :=
  Or.inl (by decide +kernel)

def cell1822 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 13], ![12, 132, 204, 276, 324], 13089970/10^8, 171108775/10^8⟩
theorem cell1822_ok : cell1822.linearCheck = true ∨ cell1822.check = true :=
  Or.inl (by decide +kernel)

def cell1823 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 14], ![12, 132, 204, 276, 348], 13089970/10^8, 146252713/10^8⟩
theorem cell1823_ok : cell1823.linearCheck = true ∨ cell1823.check = true :=
  Or.inl (by decide +kernel)

def cell1824 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 15], ![12, 132, 204, 276, 372], 13089970/10^8, 125551494/10^8⟩
theorem cell1824_ok : cell1824.linearCheck = true ∨ cell1824.check = true :=
  Or.inl (by decide +kernel)

def cell1825 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 18], ![12, 132, 204, 276, 444], 13089970/10^8, 123986085/10^8⟩
theorem cell1825_ok : cell1825.linearCheck = true ∨ cell1825.check = true :=
  Or.inl (by decide +kernel)

def cell1826 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 19], ![12, 132, 204, 276, 468], 13089970/10^8, 144112650/10^8⟩
theorem cell1826_ok : cell1826.linearCheck = true ∨ cell1826.check = true :=
  Or.inl (by decide +kernel)

def cell1827 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 11, 20], ![12, 132, 204, 276, 492], 13089970/10^8, 168725778/10^8⟩
theorem cell1827_ok : cell1827.linearCheck = true ∨ cell1827.check = true :=
  Or.inl (by decide +kernel)

def cell1828 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 12, 12], ![12, 132, 204, 300, 300], 13089970/10^8, 171965557/10^8⟩
theorem cell1828_ok : cell1828.linearCheck = true ∨ cell1828.check = true :=
  Or.inl (by decide +kernel)

def cell1829 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 12, 13], ![12, 132, 204, 300, 324], 13089970/10^8, 145863708/10^8⟩
theorem cell1829_ok : cell1829.linearCheck = true ∨ cell1829.check = true :=
  Or.inl (by decide +kernel)

def cell1830 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 12, 20], ![12, 132, 204, 300, 492], 13089970/10^8, 150367962/10^8⟩
theorem cell1830_ok : cell1830.linearCheck = true ∨ cell1830.check = true :=
  Or.inl (by decide +kernel)

def cell1831 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 12, 21], ![12, 132, 204, 300, 516], 13089970/10^8, 176425568/10^8⟩
theorem cell1831_ok : cell1831.linearCheck = true ∨ cell1831.check = true :=
  Or.inl (by decide +kernel)

def cell1832 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 13, 13], ![12, 132, 204, 324, 324], 13089970/10^8, 119763336/10^8⟩
theorem cell1832_ok : cell1832.linearCheck = true ∨ cell1832.check = true :=
  Or.inl (by decide +kernel)

def cell1833 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 13, 20], ![12, 132, 204, 324, 492], 13089970/10^8, 140782438/10^8⟩
theorem cell1833_ok : cell1833.linearCheck = true ∨ cell1833.check = true :=
  Or.inl (by decide +kernel)

def cell1834 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 13, 21], ![12, 132, 204, 324, 516], 13089970/10^8, 166293923/10^8⟩
theorem cell1834_ok : cell1834.linearCheck = true ∨ cell1834.check = true :=
  Or.inl (by decide +kernel)

def cell1835 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 16, 18], ![12, 132, 204, 396, 444], 13089970/10^8, 126105239/10^8⟩
theorem cell1835_ok : cell1835.linearCheck = true ∨ cell1835.check = true :=
  Or.inl (by decide +kernel)

def cell1836 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 16, 19], ![12, 132, 204, 396, 468], 13089970/10^8, 151471728/10^8⟩
theorem cell1836_ok : cell1836.linearCheck = true ∨ cell1836.check = true :=
  Or.inl (by decide +kernel)

def cell1837 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 16, 20], ![12, 132, 204, 396, 492], 13089970/10^8, 175053183/10^8⟩
theorem cell1837_ok : cell1837.linearCheck = true ∨ cell1837.check = true :=
  Or.inl (by decide +kernel)

def cell1838 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 17, 18], ![12, 132, 204, 420, 444], 13089970/10^8, 151471728/10^8⟩
theorem cell1838_ok : cell1838.linearCheck = true ∨ cell1838.check = true :=
  Or.inl (by decide +kernel)

def cell1839 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 17, 19], ![12, 132, 204, 420, 468], 13089970/10^8, 176536687/10^8⟩
theorem cell1839_ok : cell1839.linearCheck = true ∨ cell1839.check = true :=
  Or.inl (by decide +kernel)

def cell1840 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 18, 18], ![12, 132, 204, 444, 444], 13089970/10^8, 177554801/10^8⟩
theorem cell1840_ok : cell1840.linearCheck = true ∨ cell1840.check = true :=
  Or.inl (by decide +kernel)

def cell1841 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 20, 22], ![12, 132, 204, 492, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1841_ok : cell1841.linearCheck = true ∨ cell1841.check = true :=
  Or.inl (by decide +kernel)

def cell1842 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 21, 21], ![12, 132, 204, 516, 516], 13089970/10^8, 317748455/10^8⟩
theorem cell1842_ok : cell1842.linearCheck = true ∨ cell1842.check = true :=
  Or.inl (by decide +kernel)

def cell1843 : QuadraticCell :=
  ⟨24, ![0, 5, 8, 21, 22], ![12, 132, 204, 516, 540], 13089970/10^8, 335995716/10^8⟩
theorem cell1843_ok : cell1843.linearCheck = true ∨ cell1843.check = true :=
  Or.inl (by decide +kernel)

def cell1844 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 14], ![12, 132, 228, 228, 348], 13089970/10^8, 174986995/10^8⟩
theorem cell1844_ok : cell1844.linearCheck = true ∨ cell1844.check = true :=
  Or.inl (by decide +kernel)

def cell1845 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 15], ![12, 132, 228, 228, 372], 13089970/10^8, 154788646/10^8⟩
theorem cell1845_ok : cell1845.linearCheck = true ∨ cell1845.check = true :=
  Or.inl (by decide +kernel)

def cell1846 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 16], ![12, 132, 228, 228, 396], 13089970/10^8, 142381355/10^8⟩
theorem cell1846_ok : cell1846.linearCheck = true ∨ cell1846.check = true :=
  Or.inl (by decide +kernel)

def cell1847 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 17], ![12, 132, 228, 228, 420], 13089970/10^8, 140749751/10^8⟩
theorem cell1847_ok : cell1847.linearCheck = true ∨ cell1847.check = true :=
  Or.inl (by decide +kernel)

def cell1848 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 18], ![12, 132, 228, 228, 444], 13089970/10^8, 150350036/10^8⟩
theorem cell1848_ok : cell1848.linearCheck = true ∨ cell1848.check = true :=
  Or.inl (by decide +kernel)

def cell1849 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 9, 19], ![12, 132, 228, 228, 468], 13089970/10^8, 168718471/10^8⟩
theorem cell1849_ok : cell1849.linearCheck = true ∨ cell1849.check = true :=
  Or.inl (by decide +kernel)

def cell1850 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 13], ![12, 132, 228, 252, 324], 13089970/10^8, 180691524/10^8⟩
theorem cell1850_ok : cell1850.linearCheck = true ∨ cell1850.check = true :=
  Or.inr (by decide +kernel)

def cell1851 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 14], ![12, 132, 228, 252, 348], 13089970/10^8, 155402923/10^8⟩
theorem cell1851_ok : cell1851.linearCheck = true ∨ cell1851.check = true :=
  Or.inl (by decide +kernel)

def cell1852 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 15], ![12, 132, 228, 252, 372], 13089970/10^8, 133573601/10^8⟩
theorem cell1852_ok : cell1852.linearCheck = true ∨ cell1852.check = true :=
  Or.inl (by decide +kernel)

def cell1853 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 18], ![12, 132, 228, 252, 444], 13089970/10^8, 124311182/10^8⟩
theorem cell1853_ok : cell1853.linearCheck = true ∨ cell1853.check = true :=
  Or.inl (by decide +kernel)

def cell1854 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 19], ![12, 132, 228, 252, 468], 13089970/10^8, 142654464/10^8⟩
theorem cell1854_ok : cell1854.linearCheck = true ∨ cell1854.check = true :=
  Or.inl (by decide +kernel)

def cell1855 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 10, 20], ![12, 132, 228, 252, 492], 13089970/10^8, 166425559/10^8⟩
theorem cell1855_ok : cell1855.linearCheck = true ∨ cell1855.check = true :=
  Or.inl (by decide +kernel)

def cell1856 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 12], ![12, 132, 228, 276, 300], 13089970/10^8, 185027209/10^8⟩
theorem cell1856_ok : cell1856.linearCheck = true ∨ cell1856.check = true :=
  Or.inr (by decide +kernel)

def cell1857 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 13], ![12, 132, 228, 276, 324], 13089970/10^8, 159072609/10^8⟩
theorem cell1857_ok : cell1857.linearCheck = true ∨ cell1857.check = true :=
  Or.inl (by decide +kernel)

def cell1858 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 14], ![12, 132, 228, 276, 348], 13089970/10^8, 133298537/10^8⟩
theorem cell1858_ok : cell1858.linearCheck = true ∨ cell1858.check = true :=
  Or.inl (by decide +kernel)

def cell1859 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 15], ![12, 132, 228, 276, 372], 13089970/10^8, 110189934/10^8⟩
theorem cell1859_ok : cell1859.linearCheck = true ∨ cell1859.check = true :=
  Or.inl (by decide +kernel)

def cell1860 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 18], ![12, 132, 228, 276, 444], 13089970/10^8, 98758213/10^8⟩
theorem cell1860_ok : cell1860.linearCheck = true ∨ cell1860.check = true :=
  Or.inl (by decide +kernel)

def cell1861 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 19], ![12, 132, 228, 276, 468], 13089970/10^8, 118189370/10^8⟩
theorem cell1861_ok : cell1861.linearCheck = true ∨ cell1861.check = true :=
  Or.inl (by decide +kernel)

def cell1862 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 20], ![12, 132, 228, 276, 492], 13089970/10^8, 142660908/10^8⟩
theorem cell1862_ok : cell1862.linearCheck = true ∨ cell1862.check = true :=
  Or.inl (by decide +kernel)

def cell1863 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 11, 21], ![12, 132, 228, 276, 516], 13089970/10^8, 168725778/10^8⟩
theorem cell1863_ok : cell1863.linearCheck = true ∨ cell1863.check = true :=
  Or.inl (by decide +kernel)

def cell1864 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 12, 12], ![12, 132, 228, 300, 300], 13089970/10^8, 160873599/10^8⟩
theorem cell1864_ok : cell1864.linearCheck = true ∨ cell1864.check = true :=
  Or.inl (by decide +kernel)

def cell1865 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 12, 13], ![12, 132, 228, 300, 324], 13089970/10^8, 135151273/10^8⟩
theorem cell1865_ok : cell1865.linearCheck = true ∨ cell1865.check = true :=
  Or.inl (by decide +kernel)

def cell1866 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 12, 20], ![12, 132, 228, 300, 492], 13089970/10^8, 124330341/10^8⟩
theorem cell1866_ok : cell1866.linearCheck = true ∨ cell1866.check = true :=
  Or.inl (by decide +kernel)

def cell1867 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 12, 21], ![12, 132, 228, 300, 516], 13089970/10^8, 150367962/10^8⟩
theorem cell1867_ok : cell1867.linearCheck = true ∨ cell1867.check = true :=
  Or.inl (by decide +kernel)

def cell1868 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 13, 13], ![12, 132, 228, 324, 324], 13089970/10^8, 109610152/10^8⟩
theorem cell1868_ok : cell1868.linearCheck = true ∨ cell1868.check = true :=
  Or.inl (by decide +kernel)

def cell1869 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 13, 20], ![12, 132, 228, 324, 492], 13089970/10^8, 115536522/10^8⟩
theorem cell1869_ok : cell1869.linearCheck = true ∨ cell1869.check = true :=
  Or.inl (by decide +kernel)

def cell1870 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 13, 21], ![12, 132, 228, 324, 516], 13089970/10^8, 140782438/10^8⟩
theorem cell1870_ok : cell1870.linearCheck = true ∨ cell1870.check = true :=
  Or.inl (by decide +kernel)

def cell1871 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 16, 18], ![12, 132, 228, 396, 444], 13089970/10^8, 109217276/10^8⟩
theorem cell1871_ok : cell1871.linearCheck = true ∨ cell1871.check = true :=
  Or.inl (by decide +kernel)

def cell1872 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 16, 19], ![12, 132, 228, 396, 468], 13089970/10^8, 133376169/10^8⟩
theorem cell1872_ok : cell1872.linearCheck = true ∨ cell1872.check = true :=
  Or.inl (by decide +kernel)

def cell1873 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 16, 20], ![12, 132, 228, 396, 492], 13089970/10^8, 155475432/10^8⟩
theorem cell1873_ok : cell1873.linearCheck = true ∨ cell1873.check = true :=
  Or.inl (by decide +kernel)

def cell1874 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 16, 21], ![12, 132, 228, 396, 516], 13089970/10^8, 175053183/10^8⟩
theorem cell1874_ok : cell1874.linearCheck = true ∨ cell1874.check = true :=
  Or.inl (by decide +kernel)

def cell1875 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 16, 22], ![12, 132, 228, 396, 540], 13089970/10^8, 191732196/10^8⟩
theorem cell1875_ok : cell1875.linearCheck = true ∨ cell1875.check = true :=
  Or.inr (by decide +kernel)

def cell1876 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 17, 18], ![12, 132, 228, 420, 444], 13089970/10^8, 135233439/10^8⟩
theorem cell1876_ok : cell1876.linearCheck = true ∨ cell1876.check = true :=
  Or.inl (by decide +kernel)

def cell1877 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 17, 19], ![12, 132, 228, 420, 468], 13089970/10^8, 159151614/10^8⟩
theorem cell1877_ok : cell1877.linearCheck = true ∨ cell1877.check = true :=
  Or.inl (by decide +kernel)

def cell1878 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 17, 20], ![12, 132, 228, 420, 492], 13089970/10^8, 180766167/10^8⟩
theorem cell1878_ok : cell1878.linearCheck = true ∨ cell1878.check = true :=
  Or.inr (by decide +kernel)

def cell1879 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 18, 18], ![12, 132, 228, 444, 444], 13089970/10^8, 160954474/10^8⟩
theorem cell1879_ok : cell1879.linearCheck = true ∨ cell1879.check = true :=
  Or.inl (by decide +kernel)

def cell1880 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 18, 19], ![12, 132, 228, 444, 468], 13089970/10^8, 185105432/10^8⟩
theorem cell1880_ok : cell1880.linearCheck = true ∨ cell1880.check = true :=
  Or.inr (by decide +kernel)

def cell1881 : QuadraticCell :=
  ⟨24, ![0, 5, 9, 21, 22], ![12, 132, 228, 516, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1881_ok : cell1881.linearCheck = true ∨ cell1881.check = true :=
  Or.inl (by decide +kernel)

def cell1882 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 10, 13], ![12, 132, 252, 252, 324], 13089970/10^8, 163891825/10^8⟩
theorem cell1882_ok : cell1882.linearCheck = true ∨ cell1882.check = true :=
  Or.inl (by decide +kernel)

def cell1883 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 10, 20], ![12, 132, 252, 252, 492], 13089970/10^8, 140586070/10^8⟩
theorem cell1883_ok : cell1883.linearCheck = true ∨ cell1883.check = true :=
  Or.inl (by decide +kernel)

def cell1884 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 10, 21], ![12, 132, 252, 252, 516], 13089970/10^8, 166566910/10^8⟩
theorem cell1884_ok : cell1884.linearCheck = true ∨ cell1884.check = true :=
  Or.inl (by decide +kernel)

def cell1885 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 11, 12], ![12, 132, 252, 276, 300], 13089970/10^8, 169702485/10^8⟩
theorem cell1885_ok : cell1885.linearCheck = true ∨ cell1885.check = true :=
  Or.inl (by decide +kernel)

def cell1886 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 11, 13], ![12, 132, 252, 276, 324], 13089970/10^8, 144331990/10^8⟩
theorem cell1886_ok : cell1886.linearCheck = true ∨ cell1886.check = true :=
  Or.inl (by decide +kernel)

def cell1887 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 11, 20], ![12, 132, 252, 276, 492], 13089970/10^8, 117199130/10^8⟩
theorem cell1887_ok : cell1887.linearCheck = true ∨ cell1887.check = true :=
  Or.inl (by decide +kernel)

def cell1888 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 11, 21], ![12, 132, 252, 276, 516], 13089970/10^8, 143301656/10^8⟩
theorem cell1888_ok : cell1888.linearCheck = true ∨ cell1888.check = true :=
  Or.inl (by decide +kernel)

def cell1889 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 11, 22], ![12, 132, 252, 276, 540], 13089970/10^8, 168725778/10^8⟩
theorem cell1889_ok : cell1889.linearCheck = true ∨ cell1889.check = true :=
  Or.inl (by decide +kernel)

def cell1890 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 16, 20], ![12, 132, 252, 396, 492], 13089970/10^8, 143994736/10^8⟩
theorem cell1890_ok : cell1890.linearCheck = true ∨ cell1890.check = true :=
  Or.inl (by decide +kernel)

def cell1891 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 16, 21], ![12, 132, 252, 396, 516], 13089970/10^8, 160900485/10^8⟩
theorem cell1891_ok : cell1891.linearCheck = true ∨ cell1891.check = true :=
  Or.inl (by decide +kernel)

def cell1892 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 17, 20], ![12, 132, 252, 420, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell1892_ok : cell1892.linearCheck = true ∨ cell1892.check = true :=
  Or.inl (by decide +kernel)

def cell1893 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 17, 21], ![12, 132, 252, 420, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell1893_ok : cell1893.linearCheck = true ∨ cell1893.check = true :=
  Or.inr (by decide +kernel)

def cell1894 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 18, 18], ![12, 132, 252, 444, 444], 13089970/10^8, 153551616/10^8⟩
theorem cell1894_ok : cell1894.linearCheck = true ∨ cell1894.check = true :=
  Or.inl (by decide +kernel)

def cell1895 : QuadraticCell :=
  ⟨24, ![0, 5, 10, 18, 19], ![12, 132, 252, 444, 468], 13089970/10^8, 175988675/10^8⟩
theorem cell1895_ok : cell1895.linearCheck = true ∨ cell1895.check = true :=
  Or.inl (by decide +kernel)

def cell1896 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 12], ![12, 132, 276, 276, 300], 13089970/10^8, 151501582/10^8⟩
theorem cell1896_ok : cell1896.linearCheck = true ∨ cell1896.check = true :=
  Or.inl (by decide +kernel)

def cell1897 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 13], ![12, 132, 276, 276, 324], 13089970/10^8, 127145127/10^8⟩
theorem cell1897_ok : cell1897.linearCheck = true ∨ cell1897.check = true :=
  Or.inl (by decide +kernel)

def cell1898 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 20], ![12, 132, 276, 276, 492], 13089970/10^8, 95235478/10^8⟩
theorem cell1898_ok : cell1898.linearCheck = true ∨ cell1898.check = true :=
  Or.inl (by decide +kernel)

def cell1899 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 21], ![12, 132, 276, 276, 516], 13089970/10^8, 121198848/10^8⟩
theorem cell1899_ok : cell1899.linearCheck = true ∨ cell1899.check = true :=
  Or.inl (by decide +kernel)

def cell1900 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 22], ![12, 132, 276, 276, 540], 13089970/10^8, 145964582/10^8⟩
theorem cell1900_ok : cell1900.linearCheck = true ∨ cell1900.check = true :=
  Or.inl (by decide +kernel)

def cell1901 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 11, 23], ![12, 132, 276, 276, 564], 13089970/10^8, 168725778/10^8⟩
theorem cell1901_ok : cell1901.linearCheck = true ∨ cell1901.check = true :=
  Or.inl (by decide +kernel)

def cell1902 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 16, 20], ![12, 132, 276, 396, 492], 13089970/10^8, 143399935/10^8⟩
theorem cell1902_ok : cell1902.linearCheck = true ∨ cell1902.check = true :=
  Or.inl (by decide +kernel)

def cell1903 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 16, 21], ![12, 132, 276, 396, 516], 13089970/10^8, 156645011/10^8⟩
theorem cell1903_ok : cell1903.linearCheck = true ∨ cell1903.check = true :=
  Or.inl (by decide +kernel)

def cell1904 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 17, 20], ![12, 132, 276, 420, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell1904_ok : cell1904.linearCheck = true ∨ cell1904.check = true :=
  Or.inl (by decide +kernel)

def cell1905 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 17, 21], ![12, 132, 276, 420, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell1905_ok : cell1905.linearCheck = true ∨ cell1905.check = true :=
  Or.inr (by decide +kernel)

def cell1906 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 18, 18], ![12, 132, 276, 444, 444], 13089970/10^8, 157161195/10^8⟩
theorem cell1906_ok : cell1906.linearCheck = true ∨ cell1906.check = true :=
  Or.inl (by decide +kernel)

def cell1907 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 18, 19], ![12, 132, 276, 444, 468], 13089970/10^8, 177234513/10^8⟩
theorem cell1907_ok : cell1907.linearCheck = true ∨ cell1907.check = true :=
  Or.inl (by decide +kernel)

def cell1908 : QuadraticCell :=
  ⟨24, ![0, 5, 11, 18, 20], ![12, 132, 276, 444, 492], 13089970/10^8, 194410597/10^8⟩
theorem cell1908_ok : cell1908.linearCheck = true ∨ cell1908.check = true :=
  Or.inr (by decide +kernel)

def cell1909 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 14, 20], ![12, 132, 300, 348, 492], 13089970/10^8, 103123297/10^8⟩
theorem cell1909_ok : cell1909.linearCheck = true ∨ cell1909.check = true :=
  Or.inl (by decide +kernel)

def cell1910 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 14, 21], ![12, 132, 300, 348, 516], 13089970/10^8, 115290968/10^8⟩
theorem cell1910_ok : cell1910.linearCheck = true ∨ cell1910.check = true :=
  Or.inl (by decide +kernel)

def cell1911 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 14, 22], ![12, 132, 300, 348, 540], 13089970/10^8, 126105239/10^8⟩
theorem cell1911_ok : cell1911.linearCheck = true ∨ cell1911.check = true :=
  Or.inl (by decide +kernel)

def cell1912 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 14, 23], ![12, 132, 300, 348, 564], 13089970/10^8, 135233439/10^8⟩
theorem cell1912_ok : cell1912.linearCheck = true ∨ cell1912.check = true :=
  Or.inl (by decide +kernel)

def cell1913 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 15, 20], ![12, 132, 300, 372, 492], 13089970/10^8, 127766432/10^8⟩
theorem cell1913_ok : cell1913.linearCheck = true ∨ cell1913.check = true :=
  Or.inl (by decide +kernel)

def cell1914 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 15, 21], ![12, 132, 300, 372, 516], 13089970/10^8, 137774650/10^8⟩
theorem cell1914_ok : cell1914.linearCheck = true ∨ cell1914.check = true :=
  Or.inl (by decide +kernel)

def cell1915 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 15, 22], ![12, 132, 300, 372, 540], 13089970/10^8, 145738176/10^8⟩
theorem cell1915_ok : cell1915.linearCheck = true ∨ cell1915.check = true :=
  Or.inl (by decide +kernel)

def cell1916 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 15, 23], ![12, 132, 300, 372, 564], 13089970/10^8, 151471728/10^8⟩
theorem cell1916_ok : cell1916.linearCheck = true ∨ cell1916.check = true :=
  Or.inl (by decide +kernel)

def cell1917 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 16], ![12, 132, 300, 396, 396], 13089970/10^8, 93092178/10^8⟩
theorem cell1917_ok : cell1917.linearCheck = true ∨ cell1917.check = true :=
  Or.inl (by decide +kernel)

def cell1918 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 17], ![12, 132, 300, 396, 420], 13089970/10^8, 111114047/10^8⟩
theorem cell1918_ok : cell1918.linearCheck = true ∨ cell1918.check = true :=
  Or.inl (by decide +kernel)

def cell1919 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 18], ![12, 132, 300, 396, 444], 13089970/10^8, 127478838/10^8⟩
theorem cell1919_ok : cell1919.linearCheck = true ∨ cell1919.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell1536, cell1537, cell1538, cell1539, cell1540, cell1541, cell1542, cell1543, cell1544, cell1545, cell1546, cell1547]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1536_ok
  · exact cell1537_ok
  · exact cell1538_ok
  · exact cell1539_ok
  · exact cell1540_ok
  · exact cell1541_ok
  · exact cell1542_ok
  · exact cell1543_ok
  · exact cell1544_ok
  · exact cell1545_ok
  · exact cell1546_ok
  · exact cell1547_ok

def part1 : List QuadraticCell := [cell1548, cell1549, cell1550, cell1551, cell1552, cell1553, cell1554, cell1555, cell1556, cell1557, cell1558, cell1559]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1548_ok
  · exact cell1549_ok
  · exact cell1550_ok
  · exact cell1551_ok
  · exact cell1552_ok
  · exact cell1553_ok
  · exact cell1554_ok
  · exact cell1555_ok
  · exact cell1556_ok
  · exact cell1557_ok
  · exact cell1558_ok
  · exact cell1559_ok

def part2 : List QuadraticCell := [cell1560, cell1561, cell1562, cell1563, cell1564, cell1565, cell1566, cell1567, cell1568, cell1569, cell1570, cell1571]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1560_ok
  · exact cell1561_ok
  · exact cell1562_ok
  · exact cell1563_ok
  · exact cell1564_ok
  · exact cell1565_ok
  · exact cell1566_ok
  · exact cell1567_ok
  · exact cell1568_ok
  · exact cell1569_ok
  · exact cell1570_ok
  · exact cell1571_ok

def part3 : List QuadraticCell := [cell1572, cell1573, cell1574, cell1575, cell1576, cell1577, cell1578, cell1579, cell1580, cell1581, cell1582, cell1583]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1572_ok
  · exact cell1573_ok
  · exact cell1574_ok
  · exact cell1575_ok
  · exact cell1576_ok
  · exact cell1577_ok
  · exact cell1578_ok
  · exact cell1579_ok
  · exact cell1580_ok
  · exact cell1581_ok
  · exact cell1582_ok
  · exact cell1583_ok

def part4 : List QuadraticCell := [cell1584, cell1585, cell1586, cell1587, cell1588, cell1589, cell1590, cell1591, cell1592, cell1593, cell1594, cell1595]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1584_ok
  · exact cell1585_ok
  · exact cell1586_ok
  · exact cell1587_ok
  · exact cell1588_ok
  · exact cell1589_ok
  · exact cell1590_ok
  · exact cell1591_ok
  · exact cell1592_ok
  · exact cell1593_ok
  · exact cell1594_ok
  · exact cell1595_ok

def part5 : List QuadraticCell := [cell1596, cell1597, cell1598, cell1599, cell1600, cell1601, cell1602, cell1603, cell1604, cell1605, cell1606, cell1607]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1596_ok
  · exact cell1597_ok
  · exact cell1598_ok
  · exact cell1599_ok
  · exact cell1600_ok
  · exact cell1601_ok
  · exact cell1602_ok
  · exact cell1603_ok
  · exact cell1604_ok
  · exact cell1605_ok
  · exact cell1606_ok
  · exact cell1607_ok

def part6 : List QuadraticCell := [cell1608, cell1609, cell1610, cell1611, cell1612, cell1613, cell1614, cell1615, cell1616, cell1617, cell1618, cell1619]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1608_ok
  · exact cell1609_ok
  · exact cell1610_ok
  · exact cell1611_ok
  · exact cell1612_ok
  · exact cell1613_ok
  · exact cell1614_ok
  · exact cell1615_ok
  · exact cell1616_ok
  · exact cell1617_ok
  · exact cell1618_ok
  · exact cell1619_ok

def part7 : List QuadraticCell := [cell1620, cell1621, cell1622, cell1623, cell1624, cell1625, cell1626, cell1627, cell1628, cell1629, cell1630, cell1631]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1620_ok
  · exact cell1621_ok
  · exact cell1622_ok
  · exact cell1623_ok
  · exact cell1624_ok
  · exact cell1625_ok
  · exact cell1626_ok
  · exact cell1627_ok
  · exact cell1628_ok
  · exact cell1629_ok
  · exact cell1630_ok
  · exact cell1631_ok

def part8 : List QuadraticCell := [cell1632, cell1633, cell1634, cell1635, cell1636, cell1637, cell1638, cell1639, cell1640, cell1641, cell1642, cell1643]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1632_ok
  · exact cell1633_ok
  · exact cell1634_ok
  · exact cell1635_ok
  · exact cell1636_ok
  · exact cell1637_ok
  · exact cell1638_ok
  · exact cell1639_ok
  · exact cell1640_ok
  · exact cell1641_ok
  · exact cell1642_ok
  · exact cell1643_ok

def part9 : List QuadraticCell := [cell1644, cell1645, cell1646, cell1647, cell1648, cell1649, cell1650, cell1651, cell1652, cell1653, cell1654, cell1655]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1644_ok
  · exact cell1645_ok
  · exact cell1646_ok
  · exact cell1647_ok
  · exact cell1648_ok
  · exact cell1649_ok
  · exact cell1650_ok
  · exact cell1651_ok
  · exact cell1652_ok
  · exact cell1653_ok
  · exact cell1654_ok
  · exact cell1655_ok

def part10 : List QuadraticCell := [cell1656, cell1657, cell1658, cell1659, cell1660, cell1661, cell1662, cell1663, cell1664, cell1665, cell1666, cell1667]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1656_ok
  · exact cell1657_ok
  · exact cell1658_ok
  · exact cell1659_ok
  · exact cell1660_ok
  · exact cell1661_ok
  · exact cell1662_ok
  · exact cell1663_ok
  · exact cell1664_ok
  · exact cell1665_ok
  · exact cell1666_ok
  · exact cell1667_ok

def part11 : List QuadraticCell := [cell1668, cell1669, cell1670, cell1671, cell1672, cell1673, cell1674, cell1675, cell1676, cell1677, cell1678, cell1679]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1668_ok
  · exact cell1669_ok
  · exact cell1670_ok
  · exact cell1671_ok
  · exact cell1672_ok
  · exact cell1673_ok
  · exact cell1674_ok
  · exact cell1675_ok
  · exact cell1676_ok
  · exact cell1677_ok
  · exact cell1678_ok
  · exact cell1679_ok

def part12 : List QuadraticCell := [cell1680, cell1681, cell1682, cell1683, cell1684, cell1685, cell1686, cell1687, cell1688, cell1689, cell1690, cell1691]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1680_ok
  · exact cell1681_ok
  · exact cell1682_ok
  · exact cell1683_ok
  · exact cell1684_ok
  · exact cell1685_ok
  · exact cell1686_ok
  · exact cell1687_ok
  · exact cell1688_ok
  · exact cell1689_ok
  · exact cell1690_ok
  · exact cell1691_ok

def part13 : List QuadraticCell := [cell1692, cell1693, cell1694, cell1695, cell1696, cell1697, cell1698, cell1699, cell1700, cell1701, cell1702, cell1703]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1692_ok
  · exact cell1693_ok
  · exact cell1694_ok
  · exact cell1695_ok
  · exact cell1696_ok
  · exact cell1697_ok
  · exact cell1698_ok
  · exact cell1699_ok
  · exact cell1700_ok
  · exact cell1701_ok
  · exact cell1702_ok
  · exact cell1703_ok

def part14 : List QuadraticCell := [cell1704, cell1705, cell1706, cell1707, cell1708, cell1709, cell1710, cell1711, cell1712, cell1713, cell1714, cell1715]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1704_ok
  · exact cell1705_ok
  · exact cell1706_ok
  · exact cell1707_ok
  · exact cell1708_ok
  · exact cell1709_ok
  · exact cell1710_ok
  · exact cell1711_ok
  · exact cell1712_ok
  · exact cell1713_ok
  · exact cell1714_ok
  · exact cell1715_ok

def part15 : List QuadraticCell := [cell1716, cell1717, cell1718, cell1719, cell1720, cell1721, cell1722, cell1723, cell1724, cell1725, cell1726, cell1727]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1716_ok
  · exact cell1717_ok
  · exact cell1718_ok
  · exact cell1719_ok
  · exact cell1720_ok
  · exact cell1721_ok
  · exact cell1722_ok
  · exact cell1723_ok
  · exact cell1724_ok
  · exact cell1725_ok
  · exact cell1726_ok
  · exact cell1727_ok

def part16 : List QuadraticCell := [cell1728, cell1729, cell1730, cell1731, cell1732, cell1733, cell1734, cell1735, cell1736, cell1737, cell1738, cell1739]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1728_ok
  · exact cell1729_ok
  · exact cell1730_ok
  · exact cell1731_ok
  · exact cell1732_ok
  · exact cell1733_ok
  · exact cell1734_ok
  · exact cell1735_ok
  · exact cell1736_ok
  · exact cell1737_ok
  · exact cell1738_ok
  · exact cell1739_ok

def part17 : List QuadraticCell := [cell1740, cell1741, cell1742, cell1743, cell1744, cell1745, cell1746, cell1747, cell1748, cell1749, cell1750, cell1751]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1740_ok
  · exact cell1741_ok
  · exact cell1742_ok
  · exact cell1743_ok
  · exact cell1744_ok
  · exact cell1745_ok
  · exact cell1746_ok
  · exact cell1747_ok
  · exact cell1748_ok
  · exact cell1749_ok
  · exact cell1750_ok
  · exact cell1751_ok

def part18 : List QuadraticCell := [cell1752, cell1753, cell1754, cell1755, cell1756, cell1757, cell1758, cell1759, cell1760, cell1761, cell1762, cell1763]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1752_ok
  · exact cell1753_ok
  · exact cell1754_ok
  · exact cell1755_ok
  · exact cell1756_ok
  · exact cell1757_ok
  · exact cell1758_ok
  · exact cell1759_ok
  · exact cell1760_ok
  · exact cell1761_ok
  · exact cell1762_ok
  · exact cell1763_ok

def part19 : List QuadraticCell := [cell1764, cell1765, cell1766, cell1767, cell1768, cell1769, cell1770, cell1771, cell1772, cell1773, cell1774, cell1775]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1764_ok
  · exact cell1765_ok
  · exact cell1766_ok
  · exact cell1767_ok
  · exact cell1768_ok
  · exact cell1769_ok
  · exact cell1770_ok
  · exact cell1771_ok
  · exact cell1772_ok
  · exact cell1773_ok
  · exact cell1774_ok
  · exact cell1775_ok

def part20 : List QuadraticCell := [cell1776, cell1777, cell1778, cell1779, cell1780, cell1781, cell1782, cell1783, cell1784, cell1785, cell1786, cell1787]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1776_ok
  · exact cell1777_ok
  · exact cell1778_ok
  · exact cell1779_ok
  · exact cell1780_ok
  · exact cell1781_ok
  · exact cell1782_ok
  · exact cell1783_ok
  · exact cell1784_ok
  · exact cell1785_ok
  · exact cell1786_ok
  · exact cell1787_ok

def part21 : List QuadraticCell := [cell1788, cell1789, cell1790, cell1791, cell1792, cell1793, cell1794, cell1795, cell1796, cell1797, cell1798, cell1799]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1788_ok
  · exact cell1789_ok
  · exact cell1790_ok
  · exact cell1791_ok
  · exact cell1792_ok
  · exact cell1793_ok
  · exact cell1794_ok
  · exact cell1795_ok
  · exact cell1796_ok
  · exact cell1797_ok
  · exact cell1798_ok
  · exact cell1799_ok

def part22 : List QuadraticCell := [cell1800, cell1801, cell1802, cell1803, cell1804, cell1805, cell1806, cell1807, cell1808, cell1809, cell1810, cell1811]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1800_ok
  · exact cell1801_ok
  · exact cell1802_ok
  · exact cell1803_ok
  · exact cell1804_ok
  · exact cell1805_ok
  · exact cell1806_ok
  · exact cell1807_ok
  · exact cell1808_ok
  · exact cell1809_ok
  · exact cell1810_ok
  · exact cell1811_ok

def part23 : List QuadraticCell := [cell1812, cell1813, cell1814, cell1815, cell1816, cell1817, cell1818, cell1819, cell1820, cell1821, cell1822, cell1823]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1812_ok
  · exact cell1813_ok
  · exact cell1814_ok
  · exact cell1815_ok
  · exact cell1816_ok
  · exact cell1817_ok
  · exact cell1818_ok
  · exact cell1819_ok
  · exact cell1820_ok
  · exact cell1821_ok
  · exact cell1822_ok
  · exact cell1823_ok

def part24 : List QuadraticCell := [cell1824, cell1825, cell1826, cell1827, cell1828, cell1829, cell1830, cell1831, cell1832, cell1833, cell1834, cell1835]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1824_ok
  · exact cell1825_ok
  · exact cell1826_ok
  · exact cell1827_ok
  · exact cell1828_ok
  · exact cell1829_ok
  · exact cell1830_ok
  · exact cell1831_ok
  · exact cell1832_ok
  · exact cell1833_ok
  · exact cell1834_ok
  · exact cell1835_ok

def part25 : List QuadraticCell := [cell1836, cell1837, cell1838, cell1839, cell1840, cell1841, cell1842, cell1843, cell1844, cell1845, cell1846, cell1847]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1836_ok
  · exact cell1837_ok
  · exact cell1838_ok
  · exact cell1839_ok
  · exact cell1840_ok
  · exact cell1841_ok
  · exact cell1842_ok
  · exact cell1843_ok
  · exact cell1844_ok
  · exact cell1845_ok
  · exact cell1846_ok
  · exact cell1847_ok

def part26 : List QuadraticCell := [cell1848, cell1849, cell1850, cell1851, cell1852, cell1853, cell1854, cell1855, cell1856, cell1857, cell1858, cell1859]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1848_ok
  · exact cell1849_ok
  · exact cell1850_ok
  · exact cell1851_ok
  · exact cell1852_ok
  · exact cell1853_ok
  · exact cell1854_ok
  · exact cell1855_ok
  · exact cell1856_ok
  · exact cell1857_ok
  · exact cell1858_ok
  · exact cell1859_ok

def part27 : List QuadraticCell := [cell1860, cell1861, cell1862, cell1863, cell1864, cell1865, cell1866, cell1867, cell1868, cell1869, cell1870, cell1871]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1860_ok
  · exact cell1861_ok
  · exact cell1862_ok
  · exact cell1863_ok
  · exact cell1864_ok
  · exact cell1865_ok
  · exact cell1866_ok
  · exact cell1867_ok
  · exact cell1868_ok
  · exact cell1869_ok
  · exact cell1870_ok
  · exact cell1871_ok

def part28 : List QuadraticCell := [cell1872, cell1873, cell1874, cell1875, cell1876, cell1877, cell1878, cell1879, cell1880, cell1881, cell1882, cell1883]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1872_ok
  · exact cell1873_ok
  · exact cell1874_ok
  · exact cell1875_ok
  · exact cell1876_ok
  · exact cell1877_ok
  · exact cell1878_ok
  · exact cell1879_ok
  · exact cell1880_ok
  · exact cell1881_ok
  · exact cell1882_ok
  · exact cell1883_ok

def part29 : List QuadraticCell := [cell1884, cell1885, cell1886, cell1887, cell1888, cell1889, cell1890, cell1891, cell1892, cell1893, cell1894, cell1895]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1884_ok
  · exact cell1885_ok
  · exact cell1886_ok
  · exact cell1887_ok
  · exact cell1888_ok
  · exact cell1889_ok
  · exact cell1890_ok
  · exact cell1891_ok
  · exact cell1892_ok
  · exact cell1893_ok
  · exact cell1894_ok
  · exact cell1895_ok

def part30 : List QuadraticCell := [cell1896, cell1897, cell1898, cell1899, cell1900, cell1901, cell1902, cell1903, cell1904, cell1905, cell1906, cell1907]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1896_ok
  · exact cell1897_ok
  · exact cell1898_ok
  · exact cell1899_ok
  · exact cell1900_ok
  · exact cell1901_ok
  · exact cell1902_ok
  · exact cell1903_ok
  · exact cell1904_ok
  · exact cell1905_ok
  · exact cell1906_ok
  · exact cell1907_ok

def part31 : List QuadraticCell := [cell1908, cell1909, cell1910, cell1911, cell1912, cell1913, cell1914, cell1915, cell1916, cell1917, cell1918, cell1919]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1908_ok
  · exact cell1909_ok
  · exact cell1910_ok
  · exact cell1911_ok
  · exact cell1912_ok
  · exact cell1913_ok
  · exact cell1914_ok
  · exact cell1915_ok
  · exact cell1916_ok
  · exact cell1917_ok
  · exact cell1918_ok
  · exact cell1919_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles24_1536_1920
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_1536_1920.all_physical

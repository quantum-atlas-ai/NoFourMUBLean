module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From1152
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [1152,1536)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From1152

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_1152_1536

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell1152, cell1152_ok⟩, ⟨cell1153, cell1153_ok⟩, ⟨cell1154, cell1154_ok⟩, ⟨cell1155, cell1155_ok⟩, ⟨cell1156, cell1156_ok⟩, ⟨cell1157, cell1157_ok⟩, ⟨cell1158, cell1158_ok⟩, ⟨cell1159, cell1159_ok⟩, ⟨cell1160, cell1160_ok⟩, ⟨cell1161, cell1161_ok⟩, ⟨cell1162, cell1162_ok⟩, ⟨cell1163, cell1163_ok⟩],
  #[⟨cell1164, cell1164_ok⟩, ⟨cell1165, cell1165_ok⟩, ⟨cell1166, cell1166_ok⟩, ⟨cell1167, cell1167_ok⟩, ⟨cell1168, cell1168_ok⟩, ⟨cell1169, cell1169_ok⟩, ⟨cell1170, cell1170_ok⟩, ⟨cell1171, cell1171_ok⟩, ⟨cell1172, cell1172_ok⟩, ⟨cell1173, cell1173_ok⟩, ⟨cell1174, cell1174_ok⟩, ⟨cell1175, cell1175_ok⟩],
  #[⟨cell1176, cell1176_ok⟩, ⟨cell1177, cell1177_ok⟩, ⟨cell1178, cell1178_ok⟩, ⟨cell1179, cell1179_ok⟩, ⟨cell1180, cell1180_ok⟩, ⟨cell1181, cell1181_ok⟩, ⟨cell1182, cell1182_ok⟩, ⟨cell1183, cell1183_ok⟩, ⟨cell1184, cell1184_ok⟩, ⟨cell1185, cell1185_ok⟩, ⟨cell1186, cell1186_ok⟩, ⟨cell1187, cell1187_ok⟩],
  #[⟨cell1188, cell1188_ok⟩, ⟨cell1189, cell1189_ok⟩, ⟨cell1190, cell1190_ok⟩, ⟨cell1191, cell1191_ok⟩, ⟨cell1192, cell1192_ok⟩, ⟨cell1193, cell1193_ok⟩, ⟨cell1194, cell1194_ok⟩, ⟨cell1195, cell1195_ok⟩, ⟨cell1196, cell1196_ok⟩, ⟨cell1197, cell1197_ok⟩, ⟨cell1198, cell1198_ok⟩, ⟨cell1199, cell1199_ok⟩],
  #[⟨cell1200, cell1200_ok⟩, ⟨cell1201, cell1201_ok⟩, ⟨cell1202, cell1202_ok⟩, ⟨cell1203, cell1203_ok⟩, ⟨cell1204, cell1204_ok⟩, ⟨cell1205, cell1205_ok⟩, ⟨cell1206, cell1206_ok⟩, ⟨cell1207, cell1207_ok⟩, ⟨cell1208, cell1208_ok⟩, ⟨cell1209, cell1209_ok⟩, ⟨cell1210, cell1210_ok⟩, ⟨cell1211, cell1211_ok⟩],
  #[⟨cell1212, cell1212_ok⟩, ⟨cell1213, cell1213_ok⟩, ⟨cell1214, cell1214_ok⟩, ⟨cell1215, cell1215_ok⟩, ⟨cell1216, cell1216_ok⟩, ⟨cell1217, cell1217_ok⟩, ⟨cell1218, cell1218_ok⟩, ⟨cell1219, cell1219_ok⟩, ⟨cell1220, cell1220_ok⟩, ⟨cell1221, cell1221_ok⟩, ⟨cell1222, cell1222_ok⟩, ⟨cell1223, cell1223_ok⟩],
  #[⟨cell1224, cell1224_ok⟩, ⟨cell1225, cell1225_ok⟩, ⟨cell1226, cell1226_ok⟩, ⟨cell1227, cell1227_ok⟩, ⟨cell1228, cell1228_ok⟩, ⟨cell1229, cell1229_ok⟩, ⟨cell1230, cell1230_ok⟩, ⟨cell1231, cell1231_ok⟩, ⟨cell1232, cell1232_ok⟩, ⟨cell1233, cell1233_ok⟩, ⟨cell1234, cell1234_ok⟩, ⟨cell1235, cell1235_ok⟩],
  #[⟨cell1236, cell1236_ok⟩, ⟨cell1237, cell1237_ok⟩, ⟨cell1238, cell1238_ok⟩, ⟨cell1239, cell1239_ok⟩, ⟨cell1240, cell1240_ok⟩, ⟨cell1241, cell1241_ok⟩, ⟨cell1242, cell1242_ok⟩, ⟨cell1243, cell1243_ok⟩, ⟨cell1244, cell1244_ok⟩, ⟨cell1245, cell1245_ok⟩, ⟨cell1246, cell1246_ok⟩, ⟨cell1247, cell1247_ok⟩],
  #[⟨cell1248, cell1248_ok⟩, ⟨cell1249, cell1249_ok⟩, ⟨cell1250, cell1250_ok⟩, ⟨cell1251, cell1251_ok⟩, ⟨cell1252, cell1252_ok⟩, ⟨cell1253, cell1253_ok⟩, ⟨cell1254, cell1254_ok⟩, ⟨cell1255, cell1255_ok⟩, ⟨cell1256, cell1256_ok⟩, ⟨cell1257, cell1257_ok⟩, ⟨cell1258, cell1258_ok⟩, ⟨cell1259, cell1259_ok⟩],
  #[⟨cell1260, cell1260_ok⟩, ⟨cell1261, cell1261_ok⟩, ⟨cell1262, cell1262_ok⟩, ⟨cell1263, cell1263_ok⟩, ⟨cell1264, cell1264_ok⟩, ⟨cell1265, cell1265_ok⟩, ⟨cell1266, cell1266_ok⟩, ⟨cell1267, cell1267_ok⟩, ⟨cell1268, cell1268_ok⟩, ⟨cell1269, cell1269_ok⟩, ⟨cell1270, cell1270_ok⟩, ⟨cell1271, cell1271_ok⟩],
  #[⟨cell1272, cell1272_ok⟩, ⟨cell1273, cell1273_ok⟩, ⟨cell1274, cell1274_ok⟩, ⟨cell1275, cell1275_ok⟩, ⟨cell1276, cell1276_ok⟩, ⟨cell1277, cell1277_ok⟩, ⟨cell1278, cell1278_ok⟩, ⟨cell1279, cell1279_ok⟩, ⟨cell1280, cell1280_ok⟩, ⟨cell1281, cell1281_ok⟩, ⟨cell1282, cell1282_ok⟩, ⟨cell1283, cell1283_ok⟩],
  #[⟨cell1284, cell1284_ok⟩, ⟨cell1285, cell1285_ok⟩, ⟨cell1286, cell1286_ok⟩, ⟨cell1287, cell1287_ok⟩, ⟨cell1288, cell1288_ok⟩, ⟨cell1289, cell1289_ok⟩, ⟨cell1290, cell1290_ok⟩, ⟨cell1291, cell1291_ok⟩, ⟨cell1292, cell1292_ok⟩, ⟨cell1293, cell1293_ok⟩, ⟨cell1294, cell1294_ok⟩, ⟨cell1295, cell1295_ok⟩],
  #[⟨cell1296, cell1296_ok⟩, ⟨cell1297, cell1297_ok⟩, ⟨cell1298, cell1298_ok⟩, ⟨cell1299, cell1299_ok⟩, ⟨cell1300, cell1300_ok⟩, ⟨cell1301, cell1301_ok⟩, ⟨cell1302, cell1302_ok⟩, ⟨cell1303, cell1303_ok⟩, ⟨cell1304, cell1304_ok⟩, ⟨cell1305, cell1305_ok⟩, ⟨cell1306, cell1306_ok⟩, ⟨cell1307, cell1307_ok⟩],
  #[⟨cell1308, cell1308_ok⟩, ⟨cell1309, cell1309_ok⟩, ⟨cell1310, cell1310_ok⟩, ⟨cell1311, cell1311_ok⟩, ⟨cell1312, cell1312_ok⟩, ⟨cell1313, cell1313_ok⟩, ⟨cell1314, cell1314_ok⟩, ⟨cell1315, cell1315_ok⟩, ⟨cell1316, cell1316_ok⟩, ⟨cell1317, cell1317_ok⟩, ⟨cell1318, cell1318_ok⟩, ⟨cell1319, cell1319_ok⟩],
  #[⟨cell1320, cell1320_ok⟩, ⟨cell1321, cell1321_ok⟩, ⟨cell1322, cell1322_ok⟩, ⟨cell1323, cell1323_ok⟩, ⟨cell1324, cell1324_ok⟩, ⟨cell1325, cell1325_ok⟩, ⟨cell1326, cell1326_ok⟩, ⟨cell1327, cell1327_ok⟩, ⟨cell1328, cell1328_ok⟩, ⟨cell1329, cell1329_ok⟩, ⟨cell1330, cell1330_ok⟩, ⟨cell1331, cell1331_ok⟩],
  #[⟨cell1332, cell1332_ok⟩, ⟨cell1333, cell1333_ok⟩, ⟨cell1334, cell1334_ok⟩, ⟨cell1335, cell1335_ok⟩, ⟨cell1336, cell1336_ok⟩, ⟨cell1337, cell1337_ok⟩, ⟨cell1338, cell1338_ok⟩, ⟨cell1339, cell1339_ok⟩, ⟨cell1340, cell1340_ok⟩, ⟨cell1341, cell1341_ok⟩, ⟨cell1342, cell1342_ok⟩, ⟨cell1343, cell1343_ok⟩],
  #[⟨cell1344, cell1344_ok⟩, ⟨cell1345, cell1345_ok⟩, ⟨cell1346, cell1346_ok⟩, ⟨cell1347, cell1347_ok⟩, ⟨cell1348, cell1348_ok⟩, ⟨cell1349, cell1349_ok⟩, ⟨cell1350, cell1350_ok⟩, ⟨cell1351, cell1351_ok⟩, ⟨cell1352, cell1352_ok⟩, ⟨cell1353, cell1353_ok⟩, ⟨cell1354, cell1354_ok⟩, ⟨cell1355, cell1355_ok⟩],
  #[⟨cell1356, cell1356_ok⟩, ⟨cell1357, cell1357_ok⟩, ⟨cell1358, cell1358_ok⟩, ⟨cell1359, cell1359_ok⟩, ⟨cell1360, cell1360_ok⟩, ⟨cell1361, cell1361_ok⟩, ⟨cell1362, cell1362_ok⟩, ⟨cell1363, cell1363_ok⟩, ⟨cell1364, cell1364_ok⟩, ⟨cell1365, cell1365_ok⟩, ⟨cell1366, cell1366_ok⟩, ⟨cell1367, cell1367_ok⟩],
  #[⟨cell1368, cell1368_ok⟩, ⟨cell1369, cell1369_ok⟩, ⟨cell1370, cell1370_ok⟩, ⟨cell1371, cell1371_ok⟩, ⟨cell1372, cell1372_ok⟩, ⟨cell1373, cell1373_ok⟩, ⟨cell1374, cell1374_ok⟩, ⟨cell1375, cell1375_ok⟩, ⟨cell1376, cell1376_ok⟩, ⟨cell1377, cell1377_ok⟩, ⟨cell1378, cell1378_ok⟩, ⟨cell1379, cell1379_ok⟩],
  #[⟨cell1380, cell1380_ok⟩, ⟨cell1381, cell1381_ok⟩, ⟨cell1382, cell1382_ok⟩, ⟨cell1383, cell1383_ok⟩, ⟨cell1384, cell1384_ok⟩, ⟨cell1385, cell1385_ok⟩, ⟨cell1386, cell1386_ok⟩, ⟨cell1387, cell1387_ok⟩, ⟨cell1388, cell1388_ok⟩, ⟨cell1389, cell1389_ok⟩, ⟨cell1390, cell1390_ok⟩, ⟨cell1391, cell1391_ok⟩],
  #[⟨cell1392, cell1392_ok⟩, ⟨cell1393, cell1393_ok⟩, ⟨cell1394, cell1394_ok⟩, ⟨cell1395, cell1395_ok⟩, ⟨cell1396, cell1396_ok⟩, ⟨cell1397, cell1397_ok⟩, ⟨cell1398, cell1398_ok⟩, ⟨cell1399, cell1399_ok⟩, ⟨cell1400, cell1400_ok⟩, ⟨cell1401, cell1401_ok⟩, ⟨cell1402, cell1402_ok⟩, ⟨cell1403, cell1403_ok⟩],
  #[⟨cell1404, cell1404_ok⟩, ⟨cell1405, cell1405_ok⟩, ⟨cell1406, cell1406_ok⟩, ⟨cell1407, cell1407_ok⟩, ⟨cell1408, cell1408_ok⟩, ⟨cell1409, cell1409_ok⟩, ⟨cell1410, cell1410_ok⟩, ⟨cell1411, cell1411_ok⟩, ⟨cell1412, cell1412_ok⟩, ⟨cell1413, cell1413_ok⟩, ⟨cell1414, cell1414_ok⟩, ⟨cell1415, cell1415_ok⟩],
  #[⟨cell1416, cell1416_ok⟩, ⟨cell1417, cell1417_ok⟩, ⟨cell1418, cell1418_ok⟩, ⟨cell1419, cell1419_ok⟩, ⟨cell1420, cell1420_ok⟩, ⟨cell1421, cell1421_ok⟩, ⟨cell1422, cell1422_ok⟩, ⟨cell1423, cell1423_ok⟩, ⟨cell1424, cell1424_ok⟩, ⟨cell1425, cell1425_ok⟩, ⟨cell1426, cell1426_ok⟩, ⟨cell1427, cell1427_ok⟩],
  #[⟨cell1428, cell1428_ok⟩, ⟨cell1429, cell1429_ok⟩, ⟨cell1430, cell1430_ok⟩, ⟨cell1431, cell1431_ok⟩, ⟨cell1432, cell1432_ok⟩, ⟨cell1433, cell1433_ok⟩, ⟨cell1434, cell1434_ok⟩, ⟨cell1435, cell1435_ok⟩, ⟨cell1436, cell1436_ok⟩, ⟨cell1437, cell1437_ok⟩, ⟨cell1438, cell1438_ok⟩, ⟨cell1439, cell1439_ok⟩],
  #[⟨cell1440, cell1440_ok⟩, ⟨cell1441, cell1441_ok⟩, ⟨cell1442, cell1442_ok⟩, ⟨cell1443, cell1443_ok⟩, ⟨cell1444, cell1444_ok⟩, ⟨cell1445, cell1445_ok⟩, ⟨cell1446, cell1446_ok⟩, ⟨cell1447, cell1447_ok⟩, ⟨cell1448, cell1448_ok⟩, ⟨cell1449, cell1449_ok⟩, ⟨cell1450, cell1450_ok⟩, ⟨cell1451, cell1451_ok⟩],
  #[⟨cell1452, cell1452_ok⟩, ⟨cell1453, cell1453_ok⟩, ⟨cell1454, cell1454_ok⟩, ⟨cell1455, cell1455_ok⟩, ⟨cell1456, cell1456_ok⟩, ⟨cell1457, cell1457_ok⟩, ⟨cell1458, cell1458_ok⟩, ⟨cell1459, cell1459_ok⟩, ⟨cell1460, cell1460_ok⟩, ⟨cell1461, cell1461_ok⟩, ⟨cell1462, cell1462_ok⟩, ⟨cell1463, cell1463_ok⟩],
  #[⟨cell1464, cell1464_ok⟩, ⟨cell1465, cell1465_ok⟩, ⟨cell1466, cell1466_ok⟩, ⟨cell1467, cell1467_ok⟩, ⟨cell1468, cell1468_ok⟩, ⟨cell1469, cell1469_ok⟩, ⟨cell1470, cell1470_ok⟩, ⟨cell1471, cell1471_ok⟩, ⟨cell1472, cell1472_ok⟩, ⟨cell1473, cell1473_ok⟩, ⟨cell1474, cell1474_ok⟩, ⟨cell1475, cell1475_ok⟩],
  #[⟨cell1476, cell1476_ok⟩, ⟨cell1477, cell1477_ok⟩, ⟨cell1478, cell1478_ok⟩, ⟨cell1479, cell1479_ok⟩, ⟨cell1480, cell1480_ok⟩, ⟨cell1481, cell1481_ok⟩, ⟨cell1482, cell1482_ok⟩, ⟨cell1483, cell1483_ok⟩, ⟨cell1484, cell1484_ok⟩, ⟨cell1485, cell1485_ok⟩, ⟨cell1486, cell1486_ok⟩, ⟨cell1487, cell1487_ok⟩],
  #[⟨cell1488, cell1488_ok⟩, ⟨cell1489, cell1489_ok⟩, ⟨cell1490, cell1490_ok⟩, ⟨cell1491, cell1491_ok⟩, ⟨cell1492, cell1492_ok⟩, ⟨cell1493, cell1493_ok⟩, ⟨cell1494, cell1494_ok⟩, ⟨cell1495, cell1495_ok⟩, ⟨cell1496, cell1496_ok⟩, ⟨cell1497, cell1497_ok⟩, ⟨cell1498, cell1498_ok⟩, ⟨cell1499, cell1499_ok⟩],
  #[⟨cell1500, cell1500_ok⟩, ⟨cell1501, cell1501_ok⟩, ⟨cell1502, cell1502_ok⟩, ⟨cell1503, cell1503_ok⟩, ⟨cell1504, cell1504_ok⟩, ⟨cell1505, cell1505_ok⟩, ⟨cell1506, cell1506_ok⟩, ⟨cell1507, cell1507_ok⟩, ⟨cell1508, cell1508_ok⟩, ⟨cell1509, cell1509_ok⟩, ⟨cell1510, cell1510_ok⟩, ⟨cell1511, cell1511_ok⟩],
  #[⟨cell1512, cell1512_ok⟩, ⟨cell1513, cell1513_ok⟩, ⟨cell1514, cell1514_ok⟩, ⟨cell1515, cell1515_ok⟩, ⟨cell1516, cell1516_ok⟩, ⟨cell1517, cell1517_ok⟩, ⟨cell1518, cell1518_ok⟩, ⟨cell1519, cell1519_ok⟩, ⟨cell1520, cell1520_ok⟩, ⟨cell1521, cell1521_ok⟩, ⟨cell1522, cell1522_ok⟩, ⟨cell1523, cell1523_ok⟩],
  #[⟨cell1524, cell1524_ok⟩, ⟨cell1525, cell1525_ok⟩, ⟨cell1526, cell1526_ok⟩, ⟨cell1527, cell1527_ok⟩, ⟨cell1528, cell1528_ok⟩, ⟨cell1529, cell1529_ok⟩, ⟨cell1530, cell1530_ok⟩, ⟨cell1531, cell1531_ok⟩, ⟨cell1532, cell1532_ok⟩, ⟨cell1533, cell1533_ok⟩, ⟨cell1534, cell1534_ok⟩, ⟨cell1535, cell1535_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-1152
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell1152, cell1152_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok1152 : checkRange 1152 agrees 32 = true := by decide +kernel

private theorem ok1184 : checkRange 1184 agrees 32 = true := by decide +kernel

private theorem ok1216 : checkRange 1216 agrees 32 = true := by decide +kernel

private theorem ok1248 : checkRange 1248 agrees 32 = true := by decide +kernel

private theorem ok1280 : checkRange 1280 agrees 32 = true := by decide +kernel

private theorem ok1312 : checkRange 1312 agrees 32 = true := by decide +kernel

private theorem ok1344 : checkRange 1344 agrees 32 = true := by decide +kernel

private theorem ok1376 : checkRange 1376 agrees 32 = true := by decide +kernel

private theorem ok1408 : checkRange 1408 agrees 32 = true := by decide +kernel

private theorem ok1440 : checkRange 1440 agrees 32 = true := by decide +kernel

private theorem ok1472 : checkRange 1472 agrees 32 = true := by decide +kernel

private theorem ok1504 : checkRange 1504 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 1152 agrees 384 = true :=
  (checked_append 1152 agrees 192 192
    (checked_append 1152 agrees 96 96
    (checked_append 1152 agrees 32 64
    ok1152 (checked_append 1184 agrees 32 32
    ok1184 ok1216)) (checked_append 1248 agrees 32 64
    ok1248 (checked_append 1280 agrees 32 32
    ok1280 ok1312))) (checked_append 1344 agrees 96 96
    (checked_append 1344 agrees 32 64
    ok1344 (checked_append 1376 agrees 32 32
    ok1376 ok1408)) (checked_append 1440 agrees 32 64
    ok1440 (checked_append 1472 agrees 32 32
    ok1472 ok1504))))

theorem supply (j : Nat) (hlo : 1152 ≤ j) (hhi : j < 1536) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 1152 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From1152
end QatlibOpenQuestions.MUB6.TaoRefined

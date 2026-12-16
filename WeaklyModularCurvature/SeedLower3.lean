import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def lower3_0 : Seed :=
  ⟨2, 3, 913475097600000, 7810212084480000, 840, 336, 630, 560,
    [0, 620690867320000, 939194129880000, 753331416960000, 1362314815360000, 1680818077920000, 1599254660720000, 2372637402320000, 2759328773120000, 913475097600000, 1536625243360000, 1855128505920000, 1655099045640000, 2283687744000000, 2761442637840000, 2111836594440000, 2968794067200000, 3446548961040000, 1370212646400000, 1994592431380000, 2313095693940000, 2283687744000000, 2968794067200000, 3425531616000000, 2740425292800000, 3653900390400000, 4110637939200000],
    [0, 372414520392000, 372414520392000, 447957444992000, 808664496464000, 812324562832000, 896896480512000, 1360926125472000, 1438264399632000, 548085058560000, 921729218172000, 921975146016000, 925720123896000, 1277285570432000, 1460699298784000, 1044088375192000, 1558262858848000, 1693234763584000, 639432568320000, 1013322655776000, 1013322655776000, 1187517626880000, 1593842722176000, 1678165750584000, 1278865136640000, 1826950195200000, 1918297704960000]⟩

def lower3_1 : Seed :=
  ⟨2, 3, 913475097600000, 7947233349120000, 840, 336, 672, 560,
    [0, 636273690624000, 1018037904998400, 647948540928000, 1284222231552000, 1694770094284800, 1202130968064000, 1838404658688000, 2385394564300800, 913475097600000, 1549748788224000, 1931513002598400, 1583356835840000, 2192340234240000, 2755840502937600, 2137539262976000, 3014467822080000, 3587114143641600, 1461560156160000, 2181885634656000, 2614080921753600, 2375035253760000, 3014467822080000, 3577968090777600, 2923120312320000, 3836595409920000, 4384680468480000],
    [0, 284755166978048, 334015997952000, 300105059737600, 673524291534848, 740055311523840, 570540779827200, 952304994201600, 1154429993533440, 548085058560000, 832840225538048, 882101056512000, 861350036684800, 1207478976258048, 1376697556715520, 1131785756774400, 1657942892236800, 1875461741137920, 730780078080000, 1099587032930048, 1199278936627200, 1278865136640000, 1566779181314048, 1774396981094400, 1461560156160000, 2009645214720000, 2192340234240000]⟩

def lower3_2 : Seed :=
  ⟨2, 3, 913475097600000, 7536169555200000, 840, 420, 630, 560,
    [0, 690961932800000, 1054009728000000, 749518028800000, 1358501427200000, 1803527756800000, 1264811673600000, 1873795072000000, 2318821401600000, 913475097600000, 1604437030400000, 1967484825600000, 1685606770847750, 2294590169247750, 2740425292800000, 2236875176993750, 2968794067200000, 3513365760000000, 1370212646400000, 2061420507044000, 2424222374400000, 2283687744000000, 2979696492447750, 3425531616000000, 2740425292800000, 3653900390400000, 4110637939200000],
    [0, 286116076447750, 303682905247750, 315394124447750, 578896556447750, 678441919647750, 455928754847750, 719431186847750, 818976550047750, 456737548800000, 742853625247750, 760051562281750, 783438495471625, 983338015823875, 983742412800000, 913475097600000, 1266930684447750, 1370212646400000, 456737548800000, 742853625247750, 760051562281750, 913475097600000, 1200399968000000, 1200399968000000, 913475097600000, 1370212646400000, 1370212646400000]⟩

def lower3_3 : Seed :=
  ⟨2, 3, 913475097600000, 7673190819840000, 840, 420, 672, 560,
    [0, 625320596275200, 1000512954040320, 621163066368000, 1246483662643200, 1621676020408320, 1169248124928000, 1794568721203200, 2192340234240000, 913475097600000, 1571177167872000, 1965798410035200, 1566419855462400, 2192340234240000, 2740425292800000, 2260660929638400, 3014467822080000, 3562552880640000, 1461560156160000, 2192340234240000, 2630808281088000, 2375035253760000, 3014467822080000, 3562552880640000, 2923120312320000, 3836595409920000, 4384680468480000],
    [0, 200964521472000, 257020286300160, 196207209062400, 508867507200000, 562044907192320, 433710734438400, 737016372940800, 822127587840000, 456737548800000, 673892807270400, 739663014297600, 668835603609600, 958689161226240, 1097084722406400, 979417136793600, 1344008416348160, 1507233911040000, 548085058560000, 822127587840000, 822127587840000, 1004822607360000, 1187517626880000, 1287999887616000, 1096170117120000, 1552907665920000, 1644255175680000]⟩

theorem lowerPaths3 :
    (pathTest lower3_0 &&
     pathTest lower3_1 &&
     pathTest lower3_2 &&
     pathTest lower3_3) = true := by decide +kernel

theorem lowerSlice3_0 :
    (row lower3_0 0 &&
     row lower3_1 0 &&
     row lower3_2 0 &&
     row lower3_3 0 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 0) = true := by decide +kernel

theorem lowerSlice3_1 :
    (row lower3_0 1 &&
     row lower3_1 1 &&
     row lower3_2 1 &&
     row lower3_3 1 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 1) = true := by decide +kernel

theorem lowerSlice3_2 :
    (row lower3_0 2 &&
     row lower3_1 2 &&
     row lower3_2 2 &&
     row lower3_3 2 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 2) = true := by decide +kernel

theorem lowerSlice3_3 :
    (row lower3_0 3 &&
     row lower3_1 3 &&
     row lower3_2 3 &&
     row lower3_3 3 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 3) = true := by decide +kernel

theorem lowerSlice3_4 :
    (row lower3_0 4 &&
     row lower3_1 4 &&
     row lower3_2 4 &&
     row lower3_3 4 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 4) = true := by decide +kernel

theorem lowerSlice3_5 :
    (row lower3_0 5 &&
     row lower3_1 5 &&
     row lower3_2 5 &&
     row lower3_3 5 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 5) = true := by decide +kernel

theorem lowerSlice3_6 :
    (row lower3_0 6 &&
     row lower3_1 6 &&
     row lower3_2 6 &&
     row lower3_3 6 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 6) = true := by decide +kernel

theorem lowerSlice3_7 :
    (row lower3_0 7 &&
     row lower3_1 7 &&
     row lower3_2 7 &&
     row lower3_3 7 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 7) = true := by decide +kernel

theorem lowerSlice3_8 :
    (row lower3_0 8 &&
     row lower3_1 8 &&
     row lower3_2 8 &&
     row lower3_3 8 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 8) = true := by decide +kernel

theorem lowerSlice3_9 :
    (row lower3_0 9 &&
     row lower3_1 9 &&
     row lower3_2 9 &&
     row lower3_3 9 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 9) = true := by decide +kernel

theorem lowerSlice3_10 :
    (row lower3_0 10 &&
     row lower3_1 10 &&
     row lower3_2 10 &&
     row lower3_3 10 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 10) = true := by decide +kernel

theorem lowerSlice3_11 :
    (row lower3_0 11 &&
     row lower3_1 11 &&
     row lower3_2 11 &&
     row lower3_3 11 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 11) = true := by decide +kernel

theorem lowerSlice3_12 :
    (row lower3_0 12 &&
     row lower3_1 12 &&
     row lower3_2 12 &&
     row lower3_3 12 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 12) = true := by decide +kernel

theorem lowerSlice3_13 :
    (row lower3_0 13 &&
     row lower3_1 13 &&
     row lower3_2 13 &&
     row lower3_3 13 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 13) = true := by decide +kernel

theorem lowerSlice3_14 :
    (row lower3_0 14 &&
     row lower3_1 14 &&
     row lower3_2 14 &&
     row lower3_3 14 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 14) = true := by decide +kernel

theorem lowerSlice3_15 :
    (row lower3_0 15 &&
     row lower3_1 15 &&
     row lower3_2 15 &&
     row lower3_3 15 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 15) = true := by decide +kernel

theorem lowerSlice3_16 :
    (row lower3_0 16 &&
     row lower3_1 16 &&
     row lower3_2 16 &&
     row lower3_3 16 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 16) = true := by decide +kernel

theorem lowerSlice3_17 :
    (row lower3_0 17 &&
     row lower3_1 17 &&
     row lower3_2 17 &&
     row lower3_3 17 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 17) = true := by decide +kernel

theorem lowerSlice3_18 :
    (row lower3_0 18 &&
     row lower3_1 18 &&
     row lower3_2 18 &&
     row lower3_3 18 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 18) = true := by decide +kernel

theorem lowerSlice3_19 :
    (row lower3_0 19 &&
     row lower3_1 19 &&
     row lower3_2 19 &&
     row lower3_3 19 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 19) = true := by decide +kernel

theorem lowerSlice3_20 :
    (row lower3_0 20 &&
     row lower3_1 20 &&
     row lower3_2 20 &&
     row lower3_3 20 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 20) = true := by decide +kernel

theorem lowerSlice3_21 :
    (row lower3_0 21 &&
     row lower3_1 21 &&
     row lower3_2 21 &&
     row lower3_3 21 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 21) = true := by decide +kernel

theorem lowerSlice3_22 :
    (row lower3_0 22 &&
     row lower3_1 22 &&
     row lower3_2 22 &&
     row lower3_3 22 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 22) = true := by decide +kernel

theorem lowerSlice3_23 :
    (row lower3_0 23 &&
     row lower3_1 23 &&
     row lower3_2 23 &&
     row lower3_3 23 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 23) = true := by decide +kernel

theorem lowerSlice3_24 :
    (row lower3_0 24 &&
     row lower3_1 24 &&
     row lower3_2 24 &&
     row lower3_3 24 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 24) = true := by decide +kernel

theorem lowerSlice3_25 :
    (row lower3_0 25 &&
     row lower3_1 25 &&
     row lower3_2 25 &&
     row lower3_3 25 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 25) = true := by decide +kernel

theorem lowerSlice3_26 :
    (row lower3_0 26 &&
     row lower3_1 26 &&
     row lower3_2 26 &&
     row lower3_3 26 &&
     edges lower3_0 lower3_1 lower3_2 lower3_3 26) = true := by decide +kernel

end WeaklyModularCurvature.Seeds

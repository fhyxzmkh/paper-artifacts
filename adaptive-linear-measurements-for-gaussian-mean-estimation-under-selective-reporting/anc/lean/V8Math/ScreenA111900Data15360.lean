import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows15360_15392 : List CellEndpoint := [
  ⟨3033613,3364318⟩,
  ⟨3033571,3364282⟩,
  ⟨3033529,3364246⟩,
  ⟨3033487,3364210⟩,
  ⟨3033445,3364174⟩,
  ⟨3033403,3364138⟩,
  ⟨3033361,3364102⟩,
  ⟨3033319,3364066⟩,
  ⟨3033277,3364030⟩,
  ⟨3033235,3363994⟩,
  ⟨3033193,3363959⟩,
  ⟨3033152,3363923⟩,
  ⟨3033110,3363887⟩,
  ⟨3033068,3363851⟩,
  ⟨3033026,3363815⟩,
  ⟨3032984,3363779⟩,
  ⟨3032942,3363743⟩,
  ⟨3032900,3363707⟩,
  ⟨3032858,3363671⟩,
  ⟨3032817,3363635⟩,
  ⟨3032775,3363599⟩,
  ⟨3032733,3363564⟩,
  ⟨3032691,3363528⟩,
  ⟨3032649,3363492⟩,
  ⟨3032607,3363456⟩,
  ⟨3032565,3363420⟩,
  ⟨3032523,3363384⟩,
  ⟨3032482,3363348⟩,
  ⟨3032440,3363312⟩,
  ⟨3032398,3363277⟩,
  ⟨3032356,3363241⟩,
  ⟨3032314,3363205⟩
]

theorem screenA111900Block15360_15392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15360 screenA111900Boundary15392 screenA111900Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15360 screenA111900Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15392_15424 : List CellEndpoint := [
  ⟨3032272,3363169⟩,
  ⟨3032230,3363133⟩,
  ⟨3032189,3363097⟩,
  ⟨3032147,3363061⟩,
  ⟨3032105,3363025⟩,
  ⟨3032063,3362990⟩,
  ⟨3032021,3362954⟩,
  ⟨3031979,3362918⟩,
  ⟨3031938,3362882⟩,
  ⟨3031896,3362846⟩,
  ⟨3031854,3362810⟩,
  ⟨3031812,3362774⟩,
  ⟨3031770,3362739⟩,
  ⟨3031728,3362703⟩,
  ⟨3031687,3362667⟩,
  ⟨3031645,3362631⟩,
  ⟨3031603,3362595⟩,
  ⟨3031561,3362559⟩,
  ⟨3031519,3362524⟩,
  ⟨3031478,3362488⟩,
  ⟨3031436,3362452⟩,
  ⟨3031394,3362416⟩,
  ⟨3031352,3362380⟩,
  ⟨3031310,3362344⟩,
  ⟨3031269,3362309⟩,
  ⟨3031227,3362273⟩,
  ⟨3031185,3362237⟩,
  ⟨3031143,3362201⟩,
  ⟨3031101,3362165⟩,
  ⟨3031059,3362130⟩,
  ⟨3031018,3362094⟩,
  ⟨3030976,3362058⟩
]

theorem screenA111900Block15392_15424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15392 screenA111900Boundary15424 screenA111900Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15392 screenA111900Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15424_15456 : List CellEndpoint := [
  ⟨3030934,3362022⟩,
  ⟨3030892,3361986⟩,
  ⟨3030851,3361951⟩,
  ⟨3030809,3361915⟩,
  ⟨3030767,3361879⟩,
  ⟨3030725,3361843⟩,
  ⟨3030683,3361807⟩,
  ⟨3030642,3361772⟩,
  ⟨3030600,3361736⟩,
  ⟨3030558,3361700⟩,
  ⟨3030516,3361664⟩,
  ⟨3030474,3361628⟩,
  ⟨3030433,3361593⟩,
  ⟨3030391,3361557⟩,
  ⟨3030349,3361521⟩,
  ⟨3030307,3361485⟩,
  ⟨3030266,3361450⟩,
  ⟨3030224,3361414⟩,
  ⟨3030182,3361378⟩,
  ⟨3030140,3361342⟩,
  ⟨3030099,3361306⟩,
  ⟨3030057,3361271⟩,
  ⟨3030015,3361235⟩,
  ⟨3029973,3361199⟩,
  ⟨3029932,3361163⟩,
  ⟨3029890,3361128⟩,
  ⟨3029848,3361092⟩,
  ⟨3029806,3361056⟩,
  ⟨3029765,3361020⟩,
  ⟨3029723,3360985⟩,
  ⟨3029681,3360949⟩,
  ⟨3029639,3360913⟩
]

theorem screenA111900Block15424_15456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15424 screenA111900Boundary15456 screenA111900Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15424 screenA111900Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15456_15488 : List CellEndpoint := [
  ⟨3029598,3360877⟩,
  ⟨3029556,3360842⟩,
  ⟨3029514,3360806⟩,
  ⟨3029472,3360770⟩,
  ⟨3029431,3360734⟩,
  ⟨3029389,3360699⟩,
  ⟨3029347,3360663⟩,
  ⟨3029305,3360627⟩,
  ⟨3029264,3360592⟩,
  ⟨3029222,3360556⟩,
  ⟨3029180,3360520⟩,
  ⟨3029139,3360484⟩,
  ⟨3029097,3360449⟩,
  ⟨3029055,3360413⟩,
  ⟨3029013,3360377⟩,
  ⟨3028972,3360341⟩,
  ⟨3028930,3360306⟩,
  ⟨3028888,3360270⟩,
  ⟨3028847,3360234⟩,
  ⟨3028805,3360199⟩,
  ⟨3028763,3360163⟩,
  ⟨3028722,3360127⟩,
  ⟨3028680,3360092⟩,
  ⟨3028638,3360056⟩,
  ⟨3028597,3360020⟩,
  ⟨3028555,3359984⟩,
  ⟨3028513,3359949⟩,
  ⟨3028471,3359913⟩,
  ⟨3028430,3359877⟩,
  ⟨3028388,3359842⟩,
  ⟨3028346,3359806⟩,
  ⟨3028305,3359770⟩
]

theorem screenA111900Block15456_15488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15456 screenA111900Boundary15488 screenA111900Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15456 screenA111900Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15488_15520 : List CellEndpoint := [
  ⟨3028263,3359735⟩,
  ⟨3028221,3359699⟩,
  ⟨3028180,3359663⟩,
  ⟨3028138,3359628⟩,
  ⟨3028096,3359592⟩,
  ⟨3028055,3359556⟩,
  ⟨3028013,3359521⟩,
  ⟨3027971,3359485⟩,
  ⟨3027930,3359449⟩,
  ⟨3027888,3359414⟩,
  ⟨3027846,3359378⟩,
  ⟨3027805,3359342⟩,
  ⟨3027763,3359307⟩,
  ⟨3027722,3359271⟩,
  ⟨3027680,3359235⟩,
  ⟨3027638,3359200⟩,
  ⟨3027597,3359164⟩,
  ⟨3027555,3359128⟩,
  ⟨3027513,3359093⟩,
  ⟨3027472,3359057⟩,
  ⟨3027430,3359021⟩,
  ⟨3027388,3358986⟩,
  ⟨3027347,3358950⟩,
  ⟨3027305,3358915⟩,
  ⟨3027264,3358879⟩,
  ⟨3027222,3358843⟩,
  ⟨3027180,3358808⟩,
  ⟨3027139,3358772⟩,
  ⟨3027097,3358736⟩,
  ⟨3027055,3358701⟩,
  ⟨3027014,3358665⟩,
  ⟨3026972,3358630⟩
]

theorem screenA111900Block15488_15520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15488 screenA111900Boundary15520 screenA111900Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15488 screenA111900Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15520_15552 : List CellEndpoint := [
  ⟨3026931,3358594⟩,
  ⟨3026889,3358558⟩,
  ⟨3026847,3358523⟩,
  ⟨3026806,3358487⟩,
  ⟨3026764,3358452⟩,
  ⟨3026723,3358416⟩,
  ⟨3026681,3358380⟩,
  ⟨3026639,3358345⟩,
  ⟨3026598,3358309⟩,
  ⟨3026556,3358274⟩,
  ⟨3026515,3358238⟩,
  ⟨3026473,3358202⟩,
  ⟨3026431,3358167⟩,
  ⟨3026390,3358131⟩,
  ⟨3026348,3358096⟩,
  ⟨3026307,3358060⟩,
  ⟨3026265,3358024⟩,
  ⟨3026224,3357989⟩,
  ⟨3026182,3357953⟩,
  ⟨3026140,3357918⟩,
  ⟨3026099,3357882⟩,
  ⟨3026057,3357846⟩,
  ⟨3026016,3357811⟩,
  ⟨3025974,3357775⟩,
  ⟨3025933,3357740⟩,
  ⟨3025891,3357704⟩,
  ⟨3025849,3357669⟩,
  ⟨3025808,3357633⟩,
  ⟨3025766,3357598⟩,
  ⟨3025725,3357562⟩,
  ⟨3025683,3357526⟩,
  ⟨3025642,3357491⟩
]

theorem screenA111900Block15520_15552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15520 screenA111900Boundary15552 screenA111900Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15520 screenA111900Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15552_15584 : List CellEndpoint := [
  ⟨3025600,3357455⟩,
  ⟨3025558,3357420⟩,
  ⟨3025517,3357384⟩,
  ⟨3025475,3357349⟩,
  ⟨3025434,3357313⟩,
  ⟨3025392,3357278⟩,
  ⟨3025351,3357242⟩,
  ⟨3025309,3357206⟩,
  ⟨3025268,3357171⟩,
  ⟨3025226,3357135⟩,
  ⟨3025185,3357100⟩,
  ⟨3025143,3357064⟩,
  ⟨3025102,3357029⟩,
  ⟨3025060,3356993⟩,
  ⟨3025019,3356958⟩,
  ⟨3024977,3356922⟩,
  ⟨3024935,3356887⟩,
  ⟨3024894,3356851⟩,
  ⟨3024852,3356816⟩,
  ⟨3024811,3356780⟩,
  ⟨3024769,3356745⟩,
  ⟨3024728,3356709⟩,
  ⟨3024686,3356674⟩,
  ⟨3024645,3356638⟩,
  ⟨3024603,3356603⟩,
  ⟨3024562,3356567⟩,
  ⟨3024520,3356532⟩,
  ⟨3024479,3356496⟩,
  ⟨3024437,3356461⟩,
  ⟨3024396,3356425⟩,
  ⟨3024354,3356390⟩,
  ⟨3024313,3356354⟩
]

theorem screenA111900Block15552_15584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15552 screenA111900Boundary15584 screenA111900Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15552 screenA111900Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15584_15616 : List CellEndpoint := [
  ⟨3024271,3356319⟩,
  ⟨3024230,3356283⟩,
  ⟨3024188,3356248⟩,
  ⟨3024147,3356212⟩,
  ⟨3024105,3356177⟩,
  ⟨3024064,3356141⟩,
  ⟨3024022,3356106⟩,
  ⟨3023981,3356070⟩,
  ⟨3023939,3356035⟩,
  ⟨3023898,3355999⟩,
  ⟨3023856,3355964⟩,
  ⟨3023815,3355928⟩,
  ⟨3023774,3355893⟩,
  ⟨3023732,3355857⟩,
  ⟨3023691,3355822⟩,
  ⟨3023649,3355786⟩,
  ⟨3023608,3355751⟩,
  ⟨3023566,3355716⟩,
  ⟨3023525,3355680⟩,
  ⟨3023483,3355645⟩,
  ⟨3023442,3355609⟩,
  ⟨3023400,3355574⟩,
  ⟨3023359,3355538⟩,
  ⟨3023317,3355503⟩,
  ⟨3023276,3355467⟩,
  ⟨3023235,3355432⟩,
  ⟨3023193,3355397⟩,
  ⟨3023152,3355361⟩,
  ⟨3023110,3355326⟩,
  ⟨3023069,3355290⟩,
  ⟨3023027,3355255⟩,
  ⟨3022986,3355219⟩
]

theorem screenA111900Block15584_15616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15584 screenA111900Boundary15616 screenA111900Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15584 screenA111900Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15616_15648 : List CellEndpoint := [
  ⟨3022944,3355184⟩,
  ⟨3022903,3355148⟩,
  ⟨3022862,3355113⟩,
  ⟨3022820,3355078⟩,
  ⟨3022779,3355042⟩,
  ⟨3022737,3355007⟩,
  ⟨3022696,3354971⟩,
  ⟨3022654,3354936⟩,
  ⟨3022613,3354901⟩,
  ⟨3022572,3354865⟩,
  ⟨3022530,3354830⟩,
  ⟨3022489,3354794⟩,
  ⟨3022447,3354759⟩,
  ⟨3022406,3354724⟩,
  ⟨3022365,3354688⟩,
  ⟨3022323,3354653⟩,
  ⟨3022282,3354617⟩,
  ⟨3022240,3354582⟩,
  ⟨3022199,3354547⟩,
  ⟨3022158,3354511⟩,
  ⟨3022116,3354476⟩,
  ⟨3022075,3354440⟩,
  ⟨3022033,3354405⟩,
  ⟨3021992,3354370⟩,
  ⟨3021951,3354334⟩,
  ⟨3021909,3354299⟩,
  ⟨3021868,3354263⟩,
  ⟨3021826,3354228⟩,
  ⟨3021785,3354193⟩,
  ⟨3021744,3354157⟩,
  ⟨3021702,3354122⟩,
  ⟨3021661,3354087⟩
]

theorem screenA111900Block15616_15648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15616 screenA111900Boundary15648 screenA111900Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15616 screenA111900Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15648_15680 : List CellEndpoint := [
  ⟨3021619,3354051⟩,
  ⟨3021578,3354016⟩,
  ⟨3021537,3353980⟩,
  ⟨3021495,3353945⟩,
  ⟨3021454,3353910⟩,
  ⟨3021413,3353874⟩,
  ⟨3021371,3353839⟩,
  ⟨3021330,3353804⟩,
  ⟨3021289,3353768⟩,
  ⟨3021247,3353733⟩,
  ⟨3021206,3353698⟩,
  ⟨3021165,3353662⟩,
  ⟨3021123,3353627⟩,
  ⟨3021082,3353592⟩,
  ⟨3021040,3353556⟩,
  ⟨3020999,3353521⟩,
  ⟨3020958,3353486⟩,
  ⟨3020916,3353450⟩,
  ⟨3020875,3353415⟩,
  ⟨3020834,3353380⟩,
  ⟨3020792,3353344⟩,
  ⟨3020751,3353309⟩,
  ⟨3020710,3353274⟩,
  ⟨3020668,3353238⟩,
  ⟨3020627,3353203⟩,
  ⟨3020586,3353168⟩,
  ⟨3020544,3353132⟩,
  ⟨3020503,3353097⟩,
  ⟨3020462,3353062⟩,
  ⟨3020420,3353026⟩,
  ⟨3020379,3352991⟩,
  ⟨3020338,3352956⟩
]

theorem screenA111900Block15648_15680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15648 screenA111900Boundary15680 screenA111900Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15648 screenA111900Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15680_15712 : List CellEndpoint := [
  ⟨3020296,3352921⟩,
  ⟨3020255,3352885⟩,
  ⟨3020214,3352850⟩,
  ⟨3020173,3352815⟩,
  ⟨3020131,3352779⟩,
  ⟨3020090,3352744⟩,
  ⟨3020049,3352709⟩,
  ⟨3020007,3352673⟩,
  ⟨3019966,3352638⟩,
  ⟨3019925,3352603⟩,
  ⟨3019883,3352568⟩,
  ⟨3019842,3352532⟩,
  ⟨3019801,3352497⟩,
  ⟨3019760,3352462⟩,
  ⟨3019718,3352426⟩,
  ⟨3019677,3352391⟩,
  ⟨3019636,3352356⟩,
  ⟨3019594,3352321⟩,
  ⟨3019553,3352285⟩,
  ⟨3019512,3352250⟩,
  ⟨3019471,3352215⟩,
  ⟨3019429,3352180⟩,
  ⟨3019388,3352144⟩,
  ⟨3019347,3352109⟩,
  ⟨3019305,3352074⟩,
  ⟨3019264,3352039⟩,
  ⟨3019223,3352003⟩,
  ⟨3019182,3351968⟩,
  ⟨3019140,3351933⟩,
  ⟨3019099,3351898⟩,
  ⟨3019058,3351862⟩,
  ⟨3019017,3351827⟩
]

theorem screenA111900Block15680_15712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15680 screenA111900Boundary15712 screenA111900Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15680 screenA111900Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15712_15744 : List CellEndpoint := [
  ⟨3018975,3351792⟩,
  ⟨3018934,3351757⟩,
  ⟨3018893,3351721⟩,
  ⟨3018852,3351686⟩,
  ⟨3018810,3351651⟩,
  ⟨3018769,3351616⟩,
  ⟨3018728,3351580⟩,
  ⟨3018687,3351545⟩,
  ⟨3018645,3351510⟩,
  ⟨3018604,3351475⟩,
  ⟨3018563,3351439⟩,
  ⟨3018522,3351404⟩,
  ⟨3018480,3351369⟩,
  ⟨3018439,3351334⟩,
  ⟨3018398,3351299⟩,
  ⟨3018357,3351263⟩,
  ⟨3018316,3351228⟩,
  ⟨3018274,3351193⟩,
  ⟨3018233,3351158⟩,
  ⟨3018192,3351123⟩,
  ⟨3018151,3351087⟩,
  ⟨3018109,3351052⟩,
  ⟨3018068,3351017⟩,
  ⟨3018027,3350982⟩,
  ⟨3017986,3350947⟩,
  ⟨3017945,3350911⟩,
  ⟨3017903,3350876⟩,
  ⟨3017862,3350841⟩,
  ⟨3017821,3350806⟩,
  ⟨3017780,3350771⟩,
  ⟨3017739,3350735⟩,
  ⟨3017697,3350700⟩
]

theorem screenA111900Block15712_15744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15712 screenA111900Boundary15744 screenA111900Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15712 screenA111900Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15744_15776 : List CellEndpoint := [
  ⟨3017656,3350665⟩,
  ⟨3017615,3350630⟩,
  ⟨3017574,3350595⟩,
  ⟨3017532,3350559⟩,
  ⟨3017491,3350524⟩,
  ⟨3017450,3350489⟩,
  ⟨3017409,3350454⟩,
  ⟨3017368,3350419⟩,
  ⟨3017327,3350384⟩,
  ⟨3017285,3350348⟩,
  ⟨3017244,3350313⟩,
  ⟨3017203,3350278⟩,
  ⟨3017162,3350243⟩,
  ⟨3017121,3350208⟩,
  ⟨3017079,3350173⟩,
  ⟨3017038,3350138⟩,
  ⟨3016997,3350102⟩,
  ⟨3016956,3350067⟩,
  ⟨3016915,3350032⟩,
  ⟨3016874,3349997⟩,
  ⟨3016832,3349962⟩,
  ⟨3016791,3349927⟩,
  ⟨3016750,3349891⟩,
  ⟨3016709,3349856⟩,
  ⟨3016668,3349821⟩,
  ⟨3016627,3349786⟩,
  ⟨3016585,3349751⟩,
  ⟨3016544,3349716⟩,
  ⟨3016503,3349681⟩,
  ⟨3016462,3349646⟩,
  ⟨3016421,3349610⟩,
  ⟨3016380,3349575⟩
]

theorem screenA111900Block15744_15776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15744 screenA111900Boundary15776 screenA111900Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15744 screenA111900Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15776_15808 : List CellEndpoint := [
  ⟨3016339,3349540⟩,
  ⟨3016297,3349505⟩,
  ⟨3016256,3349470⟩,
  ⟨3016215,3349435⟩,
  ⟨3016174,3349400⟩,
  ⟨3016133,3349365⟩,
  ⟨3016092,3349330⟩,
  ⟨3016051,3349294⟩,
  ⟨3016010,3349259⟩,
  ⟨3015968,3349224⟩,
  ⟨3015927,3349189⟩,
  ⟨3015886,3349154⟩,
  ⟨3015845,3349119⟩,
  ⟨3015804,3349084⟩,
  ⟨3015763,3349049⟩,
  ⟨3015722,3349014⟩,
  ⟨3015681,3348979⟩,
  ⟨3015639,3348943⟩,
  ⟨3015598,3348908⟩,
  ⟨3015557,3348873⟩,
  ⟨3015516,3348838⟩,
  ⟨3015475,3348803⟩,
  ⟨3015434,3348768⟩,
  ⟨3015393,3348733⟩,
  ⟨3015352,3348698⟩,
  ⟨3015311,3348663⟩,
  ⟨3015270,3348628⟩,
  ⟨3015228,3348593⟩,
  ⟨3015187,3348558⟩,
  ⟨3015146,3348523⟩,
  ⟨3015105,3348487⟩,
  ⟨3015064,3348452⟩
]

theorem screenA111900Block15776_15808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15776 screenA111900Boundary15808 screenA111900Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15776 screenA111900Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15808_15840 : List CellEndpoint := [
  ⟨3015023,3348417⟩,
  ⟨3014982,3348382⟩,
  ⟨3014941,3348347⟩,
  ⟨3014900,3348312⟩,
  ⟨3014859,3348277⟩,
  ⟨3014818,3348242⟩,
  ⟨3014777,3348207⟩,
  ⟨3014735,3348172⟩,
  ⟨3014694,3348137⟩,
  ⟨3014653,3348102⟩,
  ⟨3014612,3348067⟩,
  ⟨3014571,3348032⟩,
  ⟨3014530,3347997⟩,
  ⟨3014489,3347962⟩,
  ⟨3014448,3347927⟩,
  ⟨3014407,3347892⟩,
  ⟨3014366,3347857⟩,
  ⟨3014325,3347822⟩,
  ⟨3014284,3347787⟩,
  ⟨3014243,3347752⟩,
  ⟨3014202,3347717⟩,
  ⟨3014161,3347682⟩,
  ⟨3014120,3347646⟩,
  ⟨3014079,3347611⟩,
  ⟨3014037,3347576⟩,
  ⟨3013996,3347541⟩,
  ⟨3013955,3347506⟩,
  ⟨3013914,3347471⟩,
  ⟨3013873,3347436⟩,
  ⟨3013832,3347401⟩,
  ⟨3013791,3347366⟩,
  ⟨3013750,3347331⟩
]

theorem screenA111900Block15808_15840 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15808 screenA111900Boundary15840 screenA111900Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15808 screenA111900Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15840_15872 : List CellEndpoint := [
  ⟨3013709,3347296⟩,
  ⟨3013668,3347261⟩,
  ⟨3013627,3347226⟩,
  ⟨3013586,3347191⟩,
  ⟨3013545,3347156⟩,
  ⟨3013504,3347121⟩,
  ⟨3013463,3347086⟩,
  ⟨3013422,3347051⟩,
  ⟨3013381,3347016⟩,
  ⟨3013340,3346981⟩,
  ⟨3013299,3346947⟩,
  ⟨3013258,3346912⟩,
  ⟨3013217,3346877⟩,
  ⟨3013176,3346842⟩,
  ⟨3013135,3346807⟩,
  ⟨3013094,3346772⟩,
  ⟨3013053,3346737⟩,
  ⟨3013012,3346702⟩,
  ⟨3012971,3346667⟩,
  ⟨3012930,3346632⟩,
  ⟨3012889,3346597⟩,
  ⟨3012848,3346562⟩,
  ⟨3012807,3346527⟩,
  ⟨3012766,3346492⟩,
  ⟨3012725,3346457⟩,
  ⟨3012684,3346422⟩,
  ⟨3012643,3346387⟩,
  ⟨3012602,3346352⟩,
  ⟨3012561,3346317⟩,
  ⟨3012520,3346282⟩,
  ⟨3012479,3346247⟩,
  ⟨3012438,3346212⟩
]

theorem screenA111900Block15840_15872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15840 screenA111900Boundary15872 screenA111900Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15840 screenA111900Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15360_15424 : List CellEndpoint := screenA111900Rows15360_15392++screenA111900Rows15392_15424
theorem screenA111900Block15360_15424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15360 screenA111900Boundary15424 screenA111900Rows15360_15424 :=
  screenA111900Block15360_15392.append screenA111900Block15392_15424

def screenA111900Rows15424_15488 : List CellEndpoint := screenA111900Rows15424_15456++screenA111900Rows15456_15488
theorem screenA111900Block15424_15488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15424 screenA111900Boundary15488 screenA111900Rows15424_15488 :=
  screenA111900Block15424_15456.append screenA111900Block15456_15488

def screenA111900Rows15360_15488 : List CellEndpoint := screenA111900Rows15360_15424++screenA111900Rows15424_15488
theorem screenA111900Block15360_15488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15360 screenA111900Boundary15488 screenA111900Rows15360_15488 :=
  screenA111900Block15360_15424.append screenA111900Block15424_15488

def screenA111900Rows15488_15552 : List CellEndpoint := screenA111900Rows15488_15520++screenA111900Rows15520_15552
theorem screenA111900Block15488_15552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15488 screenA111900Boundary15552 screenA111900Rows15488_15552 :=
  screenA111900Block15488_15520.append screenA111900Block15520_15552

def screenA111900Rows15552_15616 : List CellEndpoint := screenA111900Rows15552_15584++screenA111900Rows15584_15616
theorem screenA111900Block15552_15616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15552 screenA111900Boundary15616 screenA111900Rows15552_15616 :=
  screenA111900Block15552_15584.append screenA111900Block15584_15616

def screenA111900Rows15488_15616 : List CellEndpoint := screenA111900Rows15488_15552++screenA111900Rows15552_15616
theorem screenA111900Block15488_15616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15488 screenA111900Boundary15616 screenA111900Rows15488_15616 :=
  screenA111900Block15488_15552.append screenA111900Block15552_15616

def screenA111900Rows15360_15616 : List CellEndpoint := screenA111900Rows15360_15488++screenA111900Rows15488_15616
theorem screenA111900Block15360_15616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15360 screenA111900Boundary15616 screenA111900Rows15360_15616 :=
  screenA111900Block15360_15488.append screenA111900Block15488_15616

def screenA111900Rows15616_15680 : List CellEndpoint := screenA111900Rows15616_15648++screenA111900Rows15648_15680
theorem screenA111900Block15616_15680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15616 screenA111900Boundary15680 screenA111900Rows15616_15680 :=
  screenA111900Block15616_15648.append screenA111900Block15648_15680

def screenA111900Rows15680_15744 : List CellEndpoint := screenA111900Rows15680_15712++screenA111900Rows15712_15744
theorem screenA111900Block15680_15744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15680 screenA111900Boundary15744 screenA111900Rows15680_15744 :=
  screenA111900Block15680_15712.append screenA111900Block15712_15744

def screenA111900Rows15616_15744 : List CellEndpoint := screenA111900Rows15616_15680++screenA111900Rows15680_15744
theorem screenA111900Block15616_15744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15616 screenA111900Boundary15744 screenA111900Rows15616_15744 :=
  screenA111900Block15616_15680.append screenA111900Block15680_15744

def screenA111900Rows15744_15808 : List CellEndpoint := screenA111900Rows15744_15776++screenA111900Rows15776_15808
theorem screenA111900Block15744_15808 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15744 screenA111900Boundary15808 screenA111900Rows15744_15808 :=
  screenA111900Block15744_15776.append screenA111900Block15776_15808

def screenA111900Rows15808_15872 : List CellEndpoint := screenA111900Rows15808_15840++screenA111900Rows15840_15872
theorem screenA111900Block15808_15872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15808 screenA111900Boundary15872 screenA111900Rows15808_15872 :=
  screenA111900Block15808_15840.append screenA111900Block15840_15872

def screenA111900Rows15744_15872 : List CellEndpoint := screenA111900Rows15744_15808++screenA111900Rows15808_15872
theorem screenA111900Block15744_15872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15744 screenA111900Boundary15872 screenA111900Rows15744_15872 :=
  screenA111900Block15744_15808.append screenA111900Block15808_15872

def screenA111900Rows15616_15872 : List CellEndpoint := screenA111900Rows15616_15744++screenA111900Rows15744_15872
theorem screenA111900Block15616_15872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15616 screenA111900Boundary15872 screenA111900Rows15616_15872 :=
  screenA111900Block15616_15744.append screenA111900Block15744_15872

def screenA111900Rows15360_15872 : List CellEndpoint := screenA111900Rows15360_15616++screenA111900Rows15616_15872
theorem screenA111900Block15360_15872 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15360 screenA111900Boundary15872 screenA111900Rows15360_15872 :=
  screenA111900Block15360_15616.append screenA111900Block15616_15872

end V8.RealModel.ScreenGrid

import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows06656_06688 : List CellEndpoint := [
  ⟨3697565,3967993⟩,
  ⟨3697488,3967921⟩,
  ⟨3697412,3967850⟩,
  ⟨3697335,3967778⟩,
  ⟨3697259,3967707⟩,
  ⟨3697183,3967635⟩,
  ⟨3697106,3967563⟩,
  ⟨3697030,3967492⟩,
  ⟨3696953,3967420⟩,
  ⟨3696877,3967349⟩,
  ⟨3696800,3967277⟩,
  ⟨3696724,3967206⟩,
  ⟨3696648,3967134⟩,
  ⟨3696571,3967063⟩,
  ⟨3696495,3966991⟩,
  ⟨3696419,3966920⟩,
  ⟨3696342,3966848⟩,
  ⟨3696266,3966777⟩,
  ⟨3696190,3966705⟩,
  ⟨3696113,3966634⟩,
  ⟨3696037,3966562⟩,
  ⟨3695961,3966491⟩,
  ⟨3695885,3966420⟩,
  ⟨3695808,3966348⟩,
  ⟨3695732,3966277⟩,
  ⟨3695656,3966205⟩,
  ⟨3695580,3966134⟩,
  ⟨3695503,3966063⟩,
  ⟨3695427,3965991⟩,
  ⟨3695351,3965920⟩,
  ⟨3695275,3965848⟩,
  ⟨3695199,3965777⟩
]

theorem screenA213700Block06656_06688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06656 screenA213700Boundary06688 screenA213700Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6656 screenA213700Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06688_06720 : List CellEndpoint := [
  ⟨3695122,3965706⟩,
  ⟨3695046,3965635⟩,
  ⟨3694970,3965563⟩,
  ⟨3694894,3965492⟩,
  ⟨3694818,3965421⟩,
  ⟨3694742,3965349⟩,
  ⟨3694666,3965278⟩,
  ⟨3694589,3965207⟩,
  ⟨3694513,3965136⟩,
  ⟨3694437,3965064⟩,
  ⟨3694361,3964993⟩,
  ⟨3694285,3964922⟩,
  ⟨3694209,3964851⟩,
  ⟨3694133,3964779⟩,
  ⟨3694057,3964708⟩,
  ⟨3693981,3964637⟩,
  ⟨3693905,3964566⟩,
  ⟨3693829,3964495⟩,
  ⟨3693753,3964424⟩,
  ⟨3693677,3964352⟩,
  ⟨3693601,3964281⟩,
  ⟨3693525,3964210⟩,
  ⟨3693449,3964139⟩,
  ⟨3693373,3964068⟩,
  ⟨3693297,3963997⟩,
  ⟨3693221,3963926⟩,
  ⟨3693145,3963855⟩,
  ⟨3693069,3963784⟩,
  ⟨3692994,3963713⟩,
  ⟨3692918,3963642⟩,
  ⟨3692842,3963570⟩,
  ⟨3692766,3963499⟩
]

theorem screenA213700Block06688_06720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06688 screenA213700Boundary06720 screenA213700Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6688 screenA213700Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06720_06752 : List CellEndpoint := [
  ⟨3692690,3963428⟩,
  ⟨3692614,3963357⟩,
  ⟨3692538,3963286⟩,
  ⟨3692463,3963215⟩,
  ⟨3692387,3963144⟩,
  ⟨3692311,3963073⟩,
  ⟨3692235,3963002⟩,
  ⟨3692159,3962932⟩,
  ⟨3692084,3962861⟩,
  ⟨3692008,3962790⟩,
  ⟨3691932,3962719⟩,
  ⟨3691856,3962648⟩,
  ⟨3691780,3962577⟩,
  ⟨3691705,3962506⟩,
  ⟨3691629,3962435⟩,
  ⟨3691553,3962364⟩,
  ⟨3691478,3962293⟩,
  ⟨3691402,3962222⟩,
  ⟨3691326,3962152⟩,
  ⟨3691250,3962081⟩,
  ⟨3691175,3962010⟩,
  ⟨3691099,3961939⟩,
  ⟨3691023,3961868⟩,
  ⟨3690948,3961797⟩,
  ⟨3690872,3961727⟩,
  ⟨3690797,3961656⟩,
  ⟨3690721,3961585⟩,
  ⟨3690645,3961514⟩,
  ⟨3690570,3961444⟩,
  ⟨3690494,3961373⟩,
  ⟨3690419,3961302⟩,
  ⟨3690343,3961231⟩
]

theorem screenA213700Block06720_06752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06720 screenA213700Boundary06752 screenA213700Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6720 screenA213700Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06752_06784 : List CellEndpoint := [
  ⟨3690267,3961161⟩,
  ⟨3690192,3961090⟩,
  ⟨3690116,3961019⟩,
  ⟨3690041,3960949⟩,
  ⟨3689965,3960878⟩,
  ⟨3689890,3960807⟩,
  ⟨3689814,3960737⟩,
  ⟨3689739,3960666⟩,
  ⟨3689663,3960595⟩,
  ⟨3689588,3960525⟩,
  ⟨3689512,3960454⟩,
  ⟨3689437,3960383⟩,
  ⟨3689362,3960313⟩,
  ⟨3689286,3960242⟩,
  ⟨3689211,3960172⟩,
  ⟨3689135,3960101⟩,
  ⟨3689060,3960030⟩,
  ⟨3688985,3959960⟩,
  ⟨3688909,3959889⟩,
  ⟨3688834,3959819⟩,
  ⟨3688758,3959748⟩,
  ⟨3688683,3959678⟩,
  ⟨3688608,3959607⟩,
  ⟨3688532,3959537⟩,
  ⟨3688457,3959466⟩,
  ⟨3688382,3959396⟩,
  ⟨3688306,3959325⟩,
  ⟨3688231,3959255⟩,
  ⟨3688156,3959184⟩,
  ⟨3688081,3959114⟩,
  ⟨3688005,3959043⟩,
  ⟨3687930,3958973⟩
]

theorem screenA213700Block06752_06784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06752 screenA213700Boundary06784 screenA213700Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6752 screenA213700Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06784_06816 : List CellEndpoint := [
  ⟨3687855,3958902⟩,
  ⟨3687780,3958832⟩,
  ⟨3687704,3958762⟩,
  ⟨3687629,3958691⟩,
  ⟨3687554,3958621⟩,
  ⟨3687479,3958550⟩,
  ⟨3687404,3958480⟩,
  ⟨3687328,3958410⟩,
  ⟨3687253,3958339⟩,
  ⟨3687178,3958269⟩,
  ⟨3687103,3958199⟩,
  ⟨3687028,3958128⟩,
  ⟨3686953,3958058⟩,
  ⟨3686878,3957988⟩,
  ⟨3686802,3957917⟩,
  ⟨3686727,3957847⟩,
  ⟨3686652,3957777⟩,
  ⟨3686577,3957707⟩,
  ⟨3686502,3957636⟩,
  ⟨3686427,3957566⟩,
  ⟨3686352,3957496⟩,
  ⟨3686277,3957426⟩,
  ⟨3686202,3957355⟩,
  ⟨3686127,3957285⟩,
  ⟨3686052,3957215⟩,
  ⟨3685977,3957145⟩,
  ⟨3685902,3957075⟩,
  ⟨3685827,3957004⟩,
  ⟨3685752,3956934⟩,
  ⟨3685677,3956864⟩,
  ⟨3685602,3956794⟩,
  ⟨3685527,3956724⟩
]

theorem screenA213700Block06784_06816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06784 screenA213700Boundary06816 screenA213700Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6784 screenA213700Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06816_06848 : List CellEndpoint := [
  ⟨3685452,3956654⟩,
  ⟨3685377,3956584⟩,
  ⟨3685302,3956513⟩,
  ⟨3685227,3956443⟩,
  ⟨3685152,3956373⟩,
  ⟨3685078,3956303⟩,
  ⟨3685003,3956233⟩,
  ⟨3684928,3956163⟩,
  ⟨3684853,3956093⟩,
  ⟨3684778,3956023⟩,
  ⟨3684703,3955953⟩,
  ⟨3684628,3955883⟩,
  ⟨3684554,3955813⟩,
  ⟨3684479,3955743⟩,
  ⟨3684404,3955673⟩,
  ⟨3684329,3955603⟩,
  ⟨3684254,3955533⟩,
  ⟨3684180,3955463⟩,
  ⟨3684105,3955393⟩,
  ⟨3684030,3955323⟩,
  ⟨3683955,3955253⟩,
  ⟨3683880,3955183⟩,
  ⟨3683806,3955113⟩,
  ⟨3683731,3955043⟩,
  ⟨3683656,3954973⟩,
  ⟨3683582,3954903⟩,
  ⟨3683507,3954834⟩,
  ⟨3683432,3954764⟩,
  ⟨3683357,3954694⟩,
  ⟨3683283,3954624⟩,
  ⟨3683208,3954554⟩,
  ⟨3683133,3954484⟩
]

theorem screenA213700Block06816_06848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06816 screenA213700Boundary06848 screenA213700Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6816 screenA213700Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06848_06880 : List CellEndpoint := [
  ⟨3683059,3954414⟩,
  ⟨3682984,3954345⟩,
  ⟨3682910,3954275⟩,
  ⟨3682835,3954205⟩,
  ⟨3682760,3954135⟩,
  ⟨3682686,3954065⟩,
  ⟨3682611,3953996⟩,
  ⟨3682537,3953926⟩,
  ⟨3682462,3953856⟩,
  ⟨3682387,3953786⟩,
  ⟨3682313,3953716⟩,
  ⟨3682238,3953647⟩,
  ⟨3682164,3953577⟩,
  ⟨3682089,3953507⟩,
  ⟨3682015,3953438⟩,
  ⟨3681940,3953368⟩,
  ⟨3681866,3953298⟩,
  ⟨3681791,3953229⟩,
  ⟨3681717,3953159⟩,
  ⟨3681642,3953089⟩,
  ⟨3681568,3953020⟩,
  ⟨3681493,3952950⟩,
  ⟨3681419,3952880⟩,
  ⟨3681345,3952811⟩,
  ⟨3681270,3952741⟩,
  ⟨3681196,3952671⟩,
  ⟨3681121,3952602⟩,
  ⟨3681047,3952532⟩,
  ⟨3680973,3952463⟩,
  ⟨3680898,3952393⟩,
  ⟨3680824,3952323⟩,
  ⟨3680750,3952254⟩
]

theorem screenA213700Block06848_06880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06848 screenA213700Boundary06880 screenA213700Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6848 screenA213700Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06880_06912 : List CellEndpoint := [
  ⟨3680675,3952184⟩,
  ⟨3680601,3952115⟩,
  ⟨3680527,3952045⟩,
  ⟨3680452,3951976⟩,
  ⟨3680378,3951906⟩,
  ⟨3680304,3951837⟩,
  ⟨3680229,3951767⟩,
  ⟨3680155,3951698⟩,
  ⟨3680081,3951628⟩,
  ⟨3680007,3951559⟩,
  ⟨3679932,3951489⟩,
  ⟨3679858,3951420⟩,
  ⟨3679784,3951350⟩,
  ⟨3679710,3951281⟩,
  ⟨3679635,3951212⟩,
  ⟨3679561,3951142⟩,
  ⟨3679487,3951073⟩,
  ⟨3679413,3951003⟩,
  ⟨3679339,3950934⟩,
  ⟨3679264,3950865⟩,
  ⟨3679190,3950795⟩,
  ⟨3679116,3950726⟩,
  ⟨3679042,3950657⟩,
  ⟨3678968,3950587⟩,
  ⟨3678894,3950518⟩,
  ⟨3678820,3950449⟩,
  ⟨3678746,3950379⟩,
  ⟨3678671,3950310⟩,
  ⟨3678597,3950241⟩,
  ⟨3678523,3950171⟩,
  ⟨3678449,3950102⟩,
  ⟨3678375,3950033⟩
]

theorem screenA213700Block06880_06912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06880 screenA213700Boundary06912 screenA213700Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6880 screenA213700Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06912_06944 : List CellEndpoint := [
  ⟨3678301,3949964⟩,
  ⟨3678227,3949894⟩,
  ⟨3678153,3949825⟩,
  ⟨3678079,3949756⟩,
  ⟨3678005,3949687⟩,
  ⟨3677931,3949617⟩,
  ⟨3677857,3949548⟩,
  ⟨3677783,3949479⟩,
  ⟨3677709,3949410⟩,
  ⟨3677635,3949341⟩,
  ⟨3677561,3949271⟩,
  ⟨3677487,3949202⟩,
  ⟨3677413,3949133⟩,
  ⟨3677339,3949064⟩,
  ⟨3677266,3948995⟩,
  ⟨3677192,3948926⟩,
  ⟨3677118,3948857⟩,
  ⟨3677044,3948787⟩,
  ⟨3676970,3948718⟩,
  ⟨3676896,3948649⟩,
  ⟨3676822,3948580⟩,
  ⟨3676748,3948511⟩,
  ⟨3676674,3948442⟩,
  ⟨3676601,3948373⟩,
  ⟨3676527,3948304⟩,
  ⟨3676453,3948235⟩,
  ⟨3676379,3948166⟩,
  ⟨3676305,3948097⟩,
  ⟨3676232,3948028⟩,
  ⟨3676158,3947959⟩,
  ⟨3676084,3947890⟩,
  ⟨3676010,3947821⟩
]

theorem screenA213700Block06912_06944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06912 screenA213700Boundary06944 screenA213700Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6912 screenA213700Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06944_06976 : List CellEndpoint := [
  ⟨3675937,3947752⟩,
  ⟨3675863,3947683⟩,
  ⟨3675789,3947614⟩,
  ⟨3675715,3947545⟩,
  ⟨3675642,3947476⟩,
  ⟨3675568,3947407⟩,
  ⟨3675494,3947338⟩,
  ⟨3675420,3947269⟩,
  ⟨3675347,3947200⟩,
  ⟨3675273,3947131⟩,
  ⟨3675199,3947063⟩,
  ⟨3675126,3946994⟩,
  ⟨3675052,3946925⟩,
  ⟨3674978,3946856⟩,
  ⟨3674905,3946787⟩,
  ⟨3674831,3946718⟩,
  ⟨3674758,3946649⟩,
  ⟨3674684,3946581⟩,
  ⟨3674610,3946512⟩,
  ⟨3674537,3946443⟩,
  ⟨3674463,3946374⟩,
  ⟨3674390,3946305⟩,
  ⟨3674316,3946237⟩,
  ⟨3674243,3946168⟩,
  ⟨3674169,3946099⟩,
  ⟨3674095,3946030⟩,
  ⟨3674022,3945962⟩,
  ⟨3673948,3945893⟩,
  ⟨3673875,3945824⟩,
  ⟨3673801,3945755⟩,
  ⟨3673728,3945687⟩,
  ⟨3673655,3945618⟩
]

theorem screenA213700Block06944_06976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06944 screenA213700Boundary06976 screenA213700Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6944 screenA213700Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06976_07008 : List CellEndpoint := [
  ⟨3673581,3945549⟩,
  ⟨3673508,3945481⟩,
  ⟨3673434,3945412⟩,
  ⟨3673361,3945343⟩,
  ⟨3673287,3945275⟩,
  ⟨3673214,3945206⟩,
  ⟨3673140,3945137⟩,
  ⟨3673067,3945069⟩,
  ⟨3672994,3945000⟩,
  ⟨3672920,3944931⟩,
  ⟨3672847,3944863⟩,
  ⟨3672774,3944794⟩,
  ⟨3672700,3944726⟩,
  ⟨3672627,3944657⟩,
  ⟨3672553,3944588⟩,
  ⟨3672480,3944520⟩,
  ⟨3672407,3944451⟩,
  ⟨3672334,3944383⟩,
  ⟨3672260,3944314⟩,
  ⟨3672187,3944246⟩,
  ⟨3672114,3944177⟩,
  ⟨3672040,3944109⟩,
  ⟨3671967,3944040⟩,
  ⟨3671894,3943972⟩,
  ⟨3671821,3943903⟩,
  ⟨3671747,3943835⟩,
  ⟨3671674,3943766⟩,
  ⟨3671601,3943698⟩,
  ⟨3671528,3943629⟩,
  ⟨3671455,3943561⟩,
  ⟨3671381,3943492⟩,
  ⟨3671308,3943424⟩
]

theorem screenA213700Block06976_07008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06976 screenA213700Boundary07008 screenA213700Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6976 screenA213700Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07008_07040 : List CellEndpoint := [
  ⟨3671235,3943356⟩,
  ⟨3671162,3943287⟩,
  ⟨3671089,3943219⟩,
  ⟨3671016,3943150⟩,
  ⟨3670942,3943082⟩,
  ⟨3670869,3943014⟩,
  ⟨3670796,3942945⟩,
  ⟨3670723,3942877⟩,
  ⟨3670650,3942809⟩,
  ⟨3670577,3942740⟩,
  ⟨3670504,3942672⟩,
  ⟨3670431,3942604⟩,
  ⟨3670358,3942535⟩,
  ⟨3670285,3942467⟩,
  ⟨3670211,3942399⟩,
  ⟨3670138,3942330⟩,
  ⟨3670065,3942262⟩,
  ⟨3669992,3942194⟩,
  ⟨3669919,3942126⟩,
  ⟨3669846,3942057⟩,
  ⟨3669773,3941989⟩,
  ⟨3669700,3941921⟩,
  ⟨3669627,3941853⟩,
  ⟨3669554,3941784⟩,
  ⟨3669481,3941716⟩,
  ⟨3669408,3941648⟩,
  ⟨3669336,3941580⟩,
  ⟨3669263,3941512⟩,
  ⟨3669190,3941443⟩,
  ⟨3669117,3941375⟩,
  ⟨3669044,3941307⟩,
  ⟨3668971,3941239⟩
]

theorem screenA213700Block07008_07040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07008 screenA213700Boundary07040 screenA213700Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7008 screenA213700Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07040_07072 : List CellEndpoint := [
  ⟨3668898,3941171⟩,
  ⟨3668825,3941103⟩,
  ⟨3668752,3941035⟩,
  ⟨3668679,3940966⟩,
  ⟨3668607,3940898⟩,
  ⟨3668534,3940830⟩,
  ⟨3668461,3940762⟩,
  ⟨3668388,3940694⟩,
  ⟨3668315,3940626⟩,
  ⟨3668242,3940558⟩,
  ⟨3668170,3940490⟩,
  ⟨3668097,3940422⟩,
  ⟨3668024,3940354⟩,
  ⟨3667951,3940286⟩,
  ⟨3667878,3940218⟩,
  ⟨3667806,3940150⟩,
  ⟨3667733,3940082⟩,
  ⟨3667660,3940014⟩,
  ⟨3667587,3939946⟩,
  ⟨3667515,3939878⟩,
  ⟨3667442,3939810⟩,
  ⟨3667369,3939742⟩,
  ⟨3667297,3939674⟩,
  ⟨3667224,3939606⟩,
  ⟨3667151,3939538⟩,
  ⟨3667079,3939470⟩,
  ⟨3667006,3939402⟩,
  ⟨3666933,3939334⟩,
  ⟨3666861,3939266⟩,
  ⟨3666788,3939199⟩,
  ⟨3666715,3939131⟩,
  ⟨3666643,3939063⟩
]

theorem screenA213700Block07040_07072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07040 screenA213700Boundary07072 screenA213700Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7040 screenA213700Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07072_07104 : List CellEndpoint := [
  ⟨3666570,3938995⟩,
  ⟨3666497,3938927⟩,
  ⟨3666425,3938859⟩,
  ⟨3666352,3938791⟩,
  ⟨3666280,3938724⟩,
  ⟨3666207,3938656⟩,
  ⟨3666135,3938588⟩,
  ⟨3666062,3938520⟩,
  ⟨3665989,3938452⟩,
  ⟨3665917,3938385⟩,
  ⟨3665844,3938317⟩,
  ⟨3665772,3938249⟩,
  ⟨3665699,3938181⟩,
  ⟨3665627,3938113⟩,
  ⟨3665554,3938046⟩,
  ⟨3665482,3937978⟩,
  ⟨3665409,3937910⟩,
  ⟨3665337,3937843⟩,
  ⟨3665265,3937775⟩,
  ⟨3665192,3937707⟩,
  ⟨3665120,3937639⟩,
  ⟨3665047,3937572⟩,
  ⟨3664975,3937504⟩,
  ⟨3664902,3937436⟩,
  ⟨3664830,3937369⟩,
  ⟨3664758,3937301⟩,
  ⟨3664685,3937233⟩,
  ⟨3664613,3937166⟩,
  ⟨3664541,3937098⟩,
  ⟨3664468,3937031⟩,
  ⟨3664396,3936963⟩,
  ⟨3664323,3936895⟩
]

theorem screenA213700Block07072_07104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07072 screenA213700Boundary07104 screenA213700Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7072 screenA213700Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07104_07136 : List CellEndpoint := [
  ⟨3664251,3936828⟩,
  ⟨3664179,3936760⟩,
  ⟨3664107,3936693⟩,
  ⟨3664034,3936625⟩,
  ⟨3663962,3936557⟩,
  ⟨3663890,3936490⟩,
  ⟨3663817,3936422⟩,
  ⟨3663745,3936355⟩,
  ⟨3663673,3936287⟩,
  ⟨3663601,3936220⟩,
  ⟨3663528,3936152⟩,
  ⟨3663456,3936085⟩,
  ⟨3663384,3936017⟩,
  ⟨3663312,3935950⟩,
  ⟨3663239,3935882⟩,
  ⟨3663167,3935815⟩,
  ⟨3663095,3935747⟩,
  ⟨3663023,3935680⟩,
  ⟨3662951,3935613⟩,
  ⟨3662879,3935545⟩,
  ⟨3662806,3935478⟩,
  ⟨3662734,3935410⟩,
  ⟨3662662,3935343⟩,
  ⟨3662590,3935275⟩,
  ⟨3662518,3935208⟩,
  ⟨3662446,3935141⟩,
  ⟨3662374,3935073⟩,
  ⟨3662302,3935006⟩,
  ⟨3662229,3934939⟩,
  ⟨3662157,3934871⟩,
  ⟨3662085,3934804⟩,
  ⟨3662013,3934737⟩
]

theorem screenA213700Block07104_07136 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07104 screenA213700Boundary07136 screenA213700Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7104 screenA213700Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07136_07168 : List CellEndpoint := [
  ⟨3661941,3934669⟩,
  ⟨3661869,3934602⟩,
  ⟨3661797,3934535⟩,
  ⟨3661725,3934467⟩,
  ⟨3661653,3934400⟩,
  ⟨3661581,3934333⟩,
  ⟨3661509,3934266⟩,
  ⟨3661437,3934198⟩,
  ⟨3661365,3934131⟩,
  ⟨3661293,3934064⟩,
  ⟨3661221,3933997⟩,
  ⟨3661149,3933929⟩,
  ⟨3661077,3933862⟩,
  ⟨3661005,3933795⟩,
  ⟨3660933,3933728⟩,
  ⟨3660861,3933660⟩,
  ⟨3660790,3933593⟩,
  ⟨3660718,3933526⟩,
  ⟨3660646,3933459⟩,
  ⟨3660574,3933392⟩,
  ⟨3660502,3933325⟩,
  ⟨3660430,3933257⟩,
  ⟨3660358,3933190⟩,
  ⟨3660286,3933123⟩,
  ⟨3660215,3933056⟩,
  ⟨3660143,3932989⟩,
  ⟨3660071,3932922⟩,
  ⟨3659999,3932855⟩,
  ⟨3659927,3932788⟩,
  ⟨3659855,3932721⟩,
  ⟨3659784,3932654⟩,
  ⟨3659712,3932586⟩
]

theorem screenA213700Block07136_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07136 screenA213700Boundary07168 screenA213700Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7136 screenA213700Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06656_06720 : List CellEndpoint := screenA213700Rows06656_06688++screenA213700Rows06688_06720
theorem screenA213700Block06656_06720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06656 screenA213700Boundary06720 screenA213700Rows06656_06720 :=
  screenA213700Block06656_06688.append screenA213700Block06688_06720

def screenA213700Rows06720_06784 : List CellEndpoint := screenA213700Rows06720_06752++screenA213700Rows06752_06784
theorem screenA213700Block06720_06784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06720 screenA213700Boundary06784 screenA213700Rows06720_06784 :=
  screenA213700Block06720_06752.append screenA213700Block06752_06784

def screenA213700Rows06656_06784 : List CellEndpoint := screenA213700Rows06656_06720++screenA213700Rows06720_06784
theorem screenA213700Block06656_06784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06656 screenA213700Boundary06784 screenA213700Rows06656_06784 :=
  screenA213700Block06656_06720.append screenA213700Block06720_06784

def screenA213700Rows06784_06848 : List CellEndpoint := screenA213700Rows06784_06816++screenA213700Rows06816_06848
theorem screenA213700Block06784_06848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06784 screenA213700Boundary06848 screenA213700Rows06784_06848 :=
  screenA213700Block06784_06816.append screenA213700Block06816_06848

def screenA213700Rows06848_06912 : List CellEndpoint := screenA213700Rows06848_06880++screenA213700Rows06880_06912
theorem screenA213700Block06848_06912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06848 screenA213700Boundary06912 screenA213700Rows06848_06912 :=
  screenA213700Block06848_06880.append screenA213700Block06880_06912

def screenA213700Rows06784_06912 : List CellEndpoint := screenA213700Rows06784_06848++screenA213700Rows06848_06912
theorem screenA213700Block06784_06912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06784 screenA213700Boundary06912 screenA213700Rows06784_06912 :=
  screenA213700Block06784_06848.append screenA213700Block06848_06912

def screenA213700Rows06656_06912 : List CellEndpoint := screenA213700Rows06656_06784++screenA213700Rows06784_06912
theorem screenA213700Block06656_06912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06656 screenA213700Boundary06912 screenA213700Rows06656_06912 :=
  screenA213700Block06656_06784.append screenA213700Block06784_06912

def screenA213700Rows06912_06976 : List CellEndpoint := screenA213700Rows06912_06944++screenA213700Rows06944_06976
theorem screenA213700Block06912_06976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06912 screenA213700Boundary06976 screenA213700Rows06912_06976 :=
  screenA213700Block06912_06944.append screenA213700Block06944_06976

def screenA213700Rows06976_07040 : List CellEndpoint := screenA213700Rows06976_07008++screenA213700Rows07008_07040
theorem screenA213700Block06976_07040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06976 screenA213700Boundary07040 screenA213700Rows06976_07040 :=
  screenA213700Block06976_07008.append screenA213700Block07008_07040

def screenA213700Rows06912_07040 : List CellEndpoint := screenA213700Rows06912_06976++screenA213700Rows06976_07040
theorem screenA213700Block06912_07040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06912 screenA213700Boundary07040 screenA213700Rows06912_07040 :=
  screenA213700Block06912_06976.append screenA213700Block06976_07040

def screenA213700Rows07040_07104 : List CellEndpoint := screenA213700Rows07040_07072++screenA213700Rows07072_07104
theorem screenA213700Block07040_07104 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07040 screenA213700Boundary07104 screenA213700Rows07040_07104 :=
  screenA213700Block07040_07072.append screenA213700Block07072_07104

def screenA213700Rows07104_07168 : List CellEndpoint := screenA213700Rows07104_07136++screenA213700Rows07136_07168
theorem screenA213700Block07104_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07104 screenA213700Boundary07168 screenA213700Rows07104_07168 :=
  screenA213700Block07104_07136.append screenA213700Block07136_07168

def screenA213700Rows07040_07168 : List CellEndpoint := screenA213700Rows07040_07104++screenA213700Rows07104_07168
theorem screenA213700Block07040_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07040 screenA213700Boundary07168 screenA213700Rows07040_07168 :=
  screenA213700Block07040_07104.append screenA213700Block07104_07168

def screenA213700Rows06912_07168 : List CellEndpoint := screenA213700Rows06912_07040++screenA213700Rows07040_07168
theorem screenA213700Block06912_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06912 screenA213700Boundary07168 screenA213700Rows06912_07168 :=
  screenA213700Block06912_07040.append screenA213700Block07040_07168

def screenA213700Rows06656_07168 : List CellEndpoint := screenA213700Rows06656_06912++screenA213700Rows06912_07168
theorem screenA213700Block06656_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06656 screenA213700Boundary07168 screenA213700Rows06656_07168 :=
  screenA213700Block06656_06912.append screenA213700Block06912_07168

end V8.RealModel.ScreenGrid

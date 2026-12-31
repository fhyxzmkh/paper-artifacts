import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows11776_11808 : List CellEndpoint := [
  ⟨3392981,3687041⟩,
  ⟨3392933,3686998⟩,
  ⟨3392885,3686955⟩,
  ⟨3392837,3686911⟩,
  ⟨3392789,3686868⟩,
  ⟨3392741,3686825⟩,
  ⟨3392693,3686782⟩,
  ⟨3392646,3686738⟩,
  ⟨3392598,3686695⟩,
  ⟨3392550,3686652⟩,
  ⟨3392502,3686609⟩,
  ⟨3392454,3686566⟩,
  ⟨3392406,3686522⟩,
  ⟨3392358,3686479⟩,
  ⟨3392310,3686436⟩,
  ⟨3392263,3686393⟩,
  ⟨3392215,3686350⟩,
  ⟨3392167,3686306⟩,
  ⟨3392119,3686263⟩,
  ⟨3392071,3686220⟩,
  ⟨3392023,3686177⟩,
  ⟨3391975,3686134⟩,
  ⟨3391928,3686091⟩,
  ⟨3391880,3686047⟩,
  ⟨3391832,3686004⟩,
  ⟨3391784,3685961⟩,
  ⟨3391736,3685918⟩,
  ⟨3391688,3685875⟩,
  ⟨3391640,3685832⟩,
  ⟨3391593,3685789⟩,
  ⟨3391545,3685745⟩,
  ⟨3391497,3685702⟩
]

theorem screenA213700Block11776_11808 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11776 screenA213700Boundary11808 screenA213700Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11776 screenA213700Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11808_11840 : List CellEndpoint := [
  ⟨3391449,3685659⟩,
  ⟨3391401,3685616⟩,
  ⟨3391354,3685573⟩,
  ⟨3391306,3685530⟩,
  ⟨3391258,3685487⟩,
  ⟨3391210,3685443⟩,
  ⟨3391162,3685400⟩,
  ⟨3391115,3685357⟩,
  ⟨3391067,3685314⟩,
  ⟨3391019,3685271⟩,
  ⟨3390971,3685228⟩,
  ⟨3390923,3685185⟩,
  ⟨3390876,3685142⟩,
  ⟨3390828,3685099⟩,
  ⟨3390780,3685056⟩,
  ⟨3390732,3685012⟩,
  ⟨3390685,3684969⟩,
  ⟨3390637,3684926⟩,
  ⟨3390589,3684883⟩,
  ⟨3390541,3684840⟩,
  ⟨3390493,3684797⟩,
  ⟨3390446,3684754⟩,
  ⟨3390398,3684711⟩,
  ⟨3390350,3684668⟩,
  ⟨3390302,3684625⟩,
  ⟨3390255,3684582⟩,
  ⟨3390207,3684539⟩,
  ⟨3390159,3684496⟩,
  ⟨3390112,3684453⟩,
  ⟨3390064,3684410⟩,
  ⟨3390016,3684367⟩,
  ⟨3389968,3684324⟩
]

theorem screenA213700Block11808_11840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11808 screenA213700Boundary11840 screenA213700Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11808 screenA213700Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11840_11872 : List CellEndpoint := [
  ⟨3389921,3684280⟩,
  ⟨3389873,3684237⟩,
  ⟨3389825,3684194⟩,
  ⟨3389777,3684151⟩,
  ⟨3389730,3684108⟩,
  ⟨3389682,3684065⟩,
  ⟨3389634,3684022⟩,
  ⟨3389587,3683979⟩,
  ⟨3389539,3683936⟩,
  ⟨3389491,3683893⟩,
  ⟨3389444,3683850⟩,
  ⟨3389396,3683807⟩,
  ⟨3389348,3683764⟩,
  ⟨3389301,3683721⟩,
  ⟨3389253,3683678⟩,
  ⟨3389205,3683635⟩,
  ⟨3389158,3683592⟩,
  ⟨3389110,3683549⟩,
  ⟨3389062,3683506⟩,
  ⟨3389015,3683463⟩,
  ⟨3388967,3683421⟩,
  ⟨3388919,3683378⟩,
  ⟨3388872,3683335⟩,
  ⟨3388824,3683292⟩,
  ⟨3388776,3683249⟩,
  ⟨3388729,3683206⟩,
  ⟨3388681,3683163⟩,
  ⟨3388633,3683120⟩,
  ⟨3388586,3683077⟩,
  ⟨3388538,3683034⟩,
  ⟨3388490,3682991⟩,
  ⟨3388443,3682948⟩
]

theorem screenA213700Block11840_11872 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11840 screenA213700Boundary11872 screenA213700Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11840 screenA213700Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11872_11904 : List CellEndpoint := [
  ⟨3388395,3682905⟩,
  ⟨3388348,3682862⟩,
  ⟨3388300,3682819⟩,
  ⟨3388252,3682776⟩,
  ⟨3388205,3682733⟩,
  ⟨3388157,3682691⟩,
  ⟨3388110,3682648⟩,
  ⟨3388062,3682605⟩,
  ⟨3388014,3682562⟩,
  ⟨3387967,3682519⟩,
  ⟨3387919,3682476⟩,
  ⟨3387872,3682433⟩,
  ⟨3387824,3682390⟩,
  ⟨3387776,3682347⟩,
  ⟨3387729,3682304⟩,
  ⟨3387681,3682262⟩,
  ⟨3387634,3682219⟩,
  ⟨3387586,3682176⟩,
  ⟨3387539,3682133⟩,
  ⟨3387491,3682090⟩,
  ⟨3387444,3682047⟩,
  ⟨3387396,3682004⟩,
  ⟨3387348,3681961⟩,
  ⟨3387301,3681919⟩,
  ⟨3387253,3681876⟩,
  ⟨3387206,3681833⟩,
  ⟨3387158,3681790⟩,
  ⟨3387111,3681747⟩,
  ⟨3387063,3681704⟩,
  ⟨3387016,3681662⟩,
  ⟨3386968,3681619⟩,
  ⟨3386921,3681576⟩
]

theorem screenA213700Block11872_11904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11872 screenA213700Boundary11904 screenA213700Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11872 screenA213700Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11904_11936 : List CellEndpoint := [
  ⟨3386873,3681533⟩,
  ⟨3386826,3681490⟩,
  ⟨3386778,3681447⟩,
  ⟨3386730,3681405⟩,
  ⟨3386683,3681362⟩,
  ⟨3386635,3681319⟩,
  ⟨3386588,3681276⟩,
  ⟨3386540,3681233⟩,
  ⟨3386493,3681191⟩,
  ⟨3386445,3681148⟩,
  ⟨3386398,3681105⟩,
  ⟨3386351,3681062⟩,
  ⟨3386303,3681019⟩,
  ⟨3386256,3680977⟩,
  ⟨3386208,3680934⟩,
  ⟨3386161,3680891⟩,
  ⟨3386113,3680848⟩,
  ⟨3386066,3680805⟩,
  ⟨3386018,3680763⟩,
  ⟨3385971,3680720⟩,
  ⟨3385923,3680677⟩,
  ⟨3385876,3680634⟩,
  ⟨3385828,3680592⟩,
  ⟨3385781,3680549⟩,
  ⟨3385733,3680506⟩,
  ⟨3385686,3680463⟩,
  ⟨3385639,3680421⟩,
  ⟨3385591,3680378⟩,
  ⟨3385544,3680335⟩,
  ⟨3385496,3680292⟩,
  ⟨3385449,3680250⟩,
  ⟨3385401,3680207⟩
]

theorem screenA213700Block11904_11936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11904 screenA213700Boundary11936 screenA213700Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11904 screenA213700Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11936_11968 : List CellEndpoint := [
  ⟨3385354,3680164⟩,
  ⟨3385307,3680121⟩,
  ⟨3385259,3680079⟩,
  ⟨3385212,3680036⟩,
  ⟨3385164,3679993⟩,
  ⟨3385117,3679951⟩,
  ⟨3385070,3679908⟩,
  ⟨3385022,3679865⟩,
  ⟨3384975,3679822⟩,
  ⟨3384927,3679780⟩,
  ⟨3384880,3679737⟩,
  ⟨3384833,3679694⟩,
  ⟨3384785,3679652⟩,
  ⟨3384738,3679609⟩,
  ⟨3384690,3679566⟩,
  ⟨3384643,3679524⟩,
  ⟨3384596,3679481⟩,
  ⟨3384548,3679438⟩,
  ⟨3384501,3679396⟩,
  ⟨3384454,3679353⟩,
  ⟨3384406,3679310⟩,
  ⟨3384359,3679268⟩,
  ⟨3384311,3679225⟩,
  ⟨3384264,3679182⟩,
  ⟨3384217,3679140⟩,
  ⟨3384169,3679097⟩,
  ⟨3384122,3679054⟩,
  ⟨3384075,3679012⟩,
  ⟨3384027,3678969⟩,
  ⟨3383980,3678926⟩,
  ⟨3383933,3678884⟩,
  ⟨3383885,3678841⟩
]

theorem screenA213700Block11936_11968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11936 screenA213700Boundary11968 screenA213700Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11936 screenA213700Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11968_12000 : List CellEndpoint := [
  ⟨3383838,3678799⟩,
  ⟨3383791,3678756⟩,
  ⟨3383743,3678713⟩,
  ⟨3383696,3678671⟩,
  ⟨3383649,3678628⟩,
  ⟨3383601,3678585⟩,
  ⟨3383554,3678543⟩,
  ⟨3383507,3678500⟩,
  ⟨3383460,3678458⟩,
  ⟨3383412,3678415⟩,
  ⟨3383365,3678372⟩,
  ⟨3383318,3678330⟩,
  ⟨3383270,3678287⟩,
  ⟨3383223,3678245⟩,
  ⟨3383176,3678202⟩,
  ⟨3383129,3678159⟩,
  ⟨3383081,3678117⟩,
  ⟨3383034,3678074⟩,
  ⟨3382987,3678032⟩,
  ⟨3382940,3677989⟩,
  ⟨3382892,3677947⟩,
  ⟨3382845,3677904⟩,
  ⟨3382798,3677861⟩,
  ⟨3382751,3677819⟩,
  ⟨3382703,3677776⟩,
  ⟨3382656,3677734⟩,
  ⟨3382609,3677691⟩,
  ⟨3382562,3677649⟩,
  ⟨3382514,3677606⟩,
  ⟨3382467,3677564⟩,
  ⟨3382420,3677521⟩,
  ⟨3382373,3677479⟩
]

theorem screenA213700Block11968_12000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11968 screenA213700Boundary12000 screenA213700Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 11968 screenA213700Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12000_12032 : List CellEndpoint := [
  ⟨3382325,3677436⟩,
  ⟨3382278,3677394⟩,
  ⟨3382231,3677351⟩,
  ⟨3382184,3677309⟩,
  ⟨3382137,3677266⟩,
  ⟨3382089,3677223⟩,
  ⟨3382042,3677181⟩,
  ⟨3381995,3677138⟩,
  ⟨3381948,3677096⟩,
  ⟨3381901,3677053⟩,
  ⟨3381853,3677011⟩,
  ⟨3381806,3676968⟩,
  ⟨3381759,3676926⟩,
  ⟨3381712,3676883⟩,
  ⟨3381665,3676841⟩,
  ⟨3381617,3676799⟩,
  ⟨3381570,3676756⟩,
  ⟨3381523,3676714⟩,
  ⟨3381476,3676671⟩,
  ⟨3381429,3676629⟩,
  ⟨3381381,3676586⟩,
  ⟨3381334,3676544⟩,
  ⟨3381287,3676501⟩,
  ⟨3381240,3676459⟩,
  ⟨3381193,3676416⟩,
  ⟨3381146,3676374⟩,
  ⟨3381099,3676331⟩,
  ⟨3381051,3676289⟩,
  ⟨3381004,3676247⟩,
  ⟨3380957,3676204⟩,
  ⟨3380910,3676162⟩,
  ⟨3380863,3676119⟩
]

theorem screenA213700Block12000_12032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12000 screenA213700Boundary12032 screenA213700Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12000 screenA213700Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12032_12064 : List CellEndpoint := [
  ⟨3380816,3676077⟩,
  ⟨3380769,3676034⟩,
  ⟨3380721,3675992⟩,
  ⟨3380674,3675950⟩,
  ⟨3380627,3675907⟩,
  ⟨3380580,3675865⟩,
  ⟨3380533,3675822⟩,
  ⟨3380486,3675780⟩,
  ⟨3380439,3675737⟩,
  ⟨3380392,3675695⟩,
  ⟨3380345,3675653⟩,
  ⟨3380297,3675610⟩,
  ⟨3380250,3675568⟩,
  ⟨3380203,3675525⟩,
  ⟨3380156,3675483⟩,
  ⟨3380109,3675441⟩,
  ⟨3380062,3675398⟩,
  ⟨3380015,3675356⟩,
  ⟨3379968,3675314⟩,
  ⟨3379921,3675271⟩,
  ⟨3379874,3675229⟩,
  ⟨3379827,3675186⟩,
  ⟨3379780,3675144⟩,
  ⟨3379732,3675102⟩,
  ⟨3379685,3675059⟩,
  ⟨3379638,3675017⟩,
  ⟨3379591,3674975⟩,
  ⟨3379544,3674932⟩,
  ⟨3379497,3674890⟩,
  ⟨3379450,3674848⟩,
  ⟨3379403,3674805⟩,
  ⟨3379356,3674763⟩
]

theorem screenA213700Block12032_12064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12032 screenA213700Boundary12064 screenA213700Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12032 screenA213700Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12064_12096 : List CellEndpoint := [
  ⟨3379309,3674721⟩,
  ⟨3379262,3674678⟩,
  ⟨3379215,3674636⟩,
  ⟨3379168,3674594⟩,
  ⟨3379121,3674551⟩,
  ⟨3379074,3674509⟩,
  ⟨3379027,3674467⟩,
  ⟨3378980,3674424⟩,
  ⟨3378933,3674382⟩,
  ⟨3378886,3674340⟩,
  ⟨3378839,3674298⟩,
  ⟨3378792,3674255⟩,
  ⟨3378745,3674213⟩,
  ⟨3378698,3674171⟩,
  ⟨3378651,3674128⟩,
  ⟨3378604,3674086⟩,
  ⟨3378557,3674044⟩,
  ⟨3378510,3674002⟩,
  ⟨3378463,3673959⟩,
  ⟨3378416,3673917⟩,
  ⟨3378369,3673875⟩,
  ⟨3378322,3673832⟩,
  ⟨3378275,3673790⟩,
  ⟨3378228,3673748⟩,
  ⟨3378181,3673706⟩,
  ⟨3378134,3673663⟩,
  ⟨3378087,3673621⟩,
  ⟨3378040,3673579⟩,
  ⟨3377993,3673537⟩,
  ⟨3377946,3673494⟩,
  ⟨3377899,3673452⟩,
  ⟨3377852,3673410⟩
]

theorem screenA213700Block12064_12096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12064 screenA213700Boundary12096 screenA213700Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12064 screenA213700Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12096_12128 : List CellEndpoint := [
  ⟨3377805,3673368⟩,
  ⟨3377759,3673325⟩,
  ⟨3377712,3673283⟩,
  ⟨3377665,3673241⟩,
  ⟨3377618,3673199⟩,
  ⟨3377571,3673157⟩,
  ⟨3377524,3673114⟩,
  ⟨3377477,3673072⟩,
  ⟨3377430,3673030⟩,
  ⟨3377383,3672988⟩,
  ⟨3377336,3672946⟩,
  ⟨3377289,3672903⟩,
  ⟨3377242,3672861⟩,
  ⟨3377196,3672819⟩,
  ⟨3377149,3672777⟩,
  ⟨3377102,3672735⟩,
  ⟨3377055,3672692⟩,
  ⟨3377008,3672650⟩,
  ⟨3376961,3672608⟩,
  ⟨3376914,3672566⟩,
  ⟨3376867,3672524⟩,
  ⟨3376820,3672482⟩,
  ⟨3376774,3672439⟩,
  ⟨3376727,3672397⟩,
  ⟨3376680,3672355⟩,
  ⟨3376633,3672313⟩,
  ⟨3376586,3672271⟩,
  ⟨3376539,3672229⟩,
  ⟨3376492,3672186⟩,
  ⟨3376446,3672144⟩,
  ⟨3376399,3672102⟩,
  ⟨3376352,3672060⟩
]

theorem screenA213700Block12096_12128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12096 screenA213700Boundary12128 screenA213700Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12096 screenA213700Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12128_12160 : List CellEndpoint := [
  ⟨3376305,3672018⟩,
  ⟨3376258,3671976⟩,
  ⟨3376211,3671934⟩,
  ⟨3376165,3671892⟩,
  ⟨3376118,3671849⟩,
  ⟨3376071,3671807⟩,
  ⟨3376024,3671765⟩,
  ⟨3375977,3671723⟩,
  ⟨3375930,3671681⟩,
  ⟨3375884,3671639⟩,
  ⟨3375837,3671597⟩,
  ⟨3375790,3671555⟩,
  ⟨3375743,3671513⟩,
  ⟨3375696,3671470⟩,
  ⟨3375650,3671428⟩,
  ⟨3375603,3671386⟩,
  ⟨3375556,3671344⟩,
  ⟨3375509,3671302⟩,
  ⟨3375462,3671260⟩,
  ⟨3375416,3671218⟩,
  ⟨3375369,3671176⟩,
  ⟨3375322,3671134⟩,
  ⟨3375275,3671092⟩,
  ⟨3375229,3671050⟩,
  ⟨3375182,3671008⟩,
  ⟨3375135,3670966⟩,
  ⟨3375088,3670923⟩,
  ⟨3375041,3670881⟩,
  ⟨3374995,3670839⟩,
  ⟨3374948,3670797⟩,
  ⟨3374901,3670755⟩,
  ⟨3374854,3670713⟩
]

theorem screenA213700Block12128_12160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12128 screenA213700Boundary12160 screenA213700Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12128 screenA213700Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12160_12192 : List CellEndpoint := [
  ⟨3374808,3670671⟩,
  ⟨3374761,3670629⟩,
  ⟨3374714,3670587⟩,
  ⟨3374667,3670545⟩,
  ⟨3374621,3670503⟩,
  ⟨3374574,3670461⟩,
  ⟨3374527,3670419⟩,
  ⟨3374481,3670377⟩,
  ⟨3374434,3670335⟩,
  ⟨3374387,3670293⟩,
  ⟨3374340,3670251⟩,
  ⟨3374294,3670209⟩,
  ⟨3374247,3670167⟩,
  ⟨3374200,3670125⟩,
  ⟨3374153,3670083⟩,
  ⟨3374107,3670041⟩,
  ⟨3374060,3669999⟩,
  ⟨3374013,3669957⟩,
  ⟨3373967,3669915⟩,
  ⟨3373920,3669873⟩,
  ⟨3373873,3669831⟩,
  ⟨3373827,3669789⟩,
  ⟨3373780,3669747⟩,
  ⟨3373733,3669705⟩,
  ⟨3373687,3669663⟩,
  ⟨3373640,3669621⟩,
  ⟨3373593,3669579⟩,
  ⟨3373547,3669537⟩,
  ⟨3373500,3669495⟩,
  ⟨3373453,3669453⟩,
  ⟨3373407,3669411⟩,
  ⟨3373360,3669370⟩
]

theorem screenA213700Block12160_12192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12160 screenA213700Boundary12192 screenA213700Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12160 screenA213700Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12192_12224 : List CellEndpoint := [
  ⟨3373313,3669328⟩,
  ⟨3373267,3669286⟩,
  ⟨3373220,3669244⟩,
  ⟨3373173,3669202⟩,
  ⟨3373127,3669160⟩,
  ⟨3373080,3669118⟩,
  ⟨3373033,3669076⟩,
  ⟨3372987,3669034⟩,
  ⟨3372940,3668992⟩,
  ⟨3372894,3668950⟩,
  ⟨3372847,3668908⟩,
  ⟨3372800,3668866⟩,
  ⟨3372754,3668825⟩,
  ⟨3372707,3668783⟩,
  ⟨3372660,3668741⟩,
  ⟨3372614,3668699⟩,
  ⟨3372567,3668657⟩,
  ⟨3372521,3668615⟩,
  ⟨3372474,3668573⟩,
  ⟨3372427,3668531⟩,
  ⟨3372381,3668489⟩,
  ⟨3372334,3668448⟩,
  ⟨3372288,3668406⟩,
  ⟨3372241,3668364⟩,
  ⟨3372194,3668322⟩,
  ⟨3372148,3668280⟩,
  ⟨3372101,3668238⟩,
  ⟨3372055,3668196⟩,
  ⟨3372008,3668154⟩,
  ⟨3371962,3668113⟩,
  ⟨3371915,3668071⟩,
  ⟨3371868,3668029⟩
]

theorem screenA213700Block12192_12224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12192 screenA213700Boundary12224 screenA213700Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12192 screenA213700Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12224_12256 : List CellEndpoint := [
  ⟨3371822,3667987⟩,
  ⟨3371775,3667945⟩,
  ⟨3371729,3667903⟩,
  ⟨3371682,3667862⟩,
  ⟨3371636,3667820⟩,
  ⟨3371589,3667778⟩,
  ⟨3371543,3667736⟩,
  ⟨3371496,3667694⟩,
  ⟨3371450,3667652⟩,
  ⟨3371403,3667611⟩,
  ⟨3371356,3667569⟩,
  ⟨3371310,3667527⟩,
  ⟨3371263,3667485⟩,
  ⟨3371217,3667443⟩,
  ⟨3371170,3667402⟩,
  ⟨3371124,3667360⟩,
  ⟨3371077,3667318⟩,
  ⟨3371031,3667276⟩,
  ⟨3370984,3667234⟩,
  ⟨3370938,3667193⟩,
  ⟨3370891,3667151⟩,
  ⟨3370845,3667109⟩,
  ⟨3370798,3667067⟩,
  ⟨3370752,3667025⟩,
  ⟨3370705,3666984⟩,
  ⟨3370659,3666942⟩,
  ⟨3370612,3666900⟩,
  ⟨3370566,3666858⟩,
  ⟨3370519,3666817⟩,
  ⟨3370473,3666775⟩,
  ⟨3370426,3666733⟩,
  ⟨3370380,3666691⟩
]

theorem screenA213700Block12224_12256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12224 screenA213700Boundary12256 screenA213700Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12224 screenA213700Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows12256_12288 : List CellEndpoint := [
  ⟨3370333,3666650⟩,
  ⟨3370287,3666608⟩,
  ⟨3370240,3666566⟩,
  ⟨3370194,3666524⟩,
  ⟨3370148,3666483⟩,
  ⟨3370101,3666441⟩,
  ⟨3370055,3666399⟩,
  ⟨3370008,3666357⟩,
  ⟨3369962,3666316⟩,
  ⟨3369915,3666274⟩,
  ⟨3369869,3666232⟩,
  ⟨3369822,3666191⟩,
  ⟨3369776,3666149⟩,
  ⟨3369730,3666107⟩,
  ⟨3369683,3666065⟩,
  ⟨3369637,3666024⟩,
  ⟨3369590,3665982⟩,
  ⟨3369544,3665940⟩,
  ⟨3369498,3665899⟩,
  ⟨3369451,3665857⟩,
  ⟨3369405,3665815⟩,
  ⟨3369358,3665774⟩,
  ⟨3369312,3665732⟩,
  ⟨3369265,3665690⟩,
  ⟨3369219,3665649⟩,
  ⟨3369173,3665607⟩,
  ⟨3369126,3665565⟩,
  ⟨3369080,3665524⟩,
  ⟨3369034,3665482⟩,
  ⟨3368987,3665440⟩,
  ⟨3368941,3665399⟩,
  ⟨3368894,3665357⟩
]

theorem screenA213700Block12256_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12256 screenA213700Boundary12288 screenA213700Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 12256 screenA213700Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows11776_11840 : List CellEndpoint := screenA213700Rows11776_11808++screenA213700Rows11808_11840
theorem screenA213700Block11776_11840 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11776 screenA213700Boundary11840 screenA213700Rows11776_11840 :=
  screenA213700Block11776_11808.append screenA213700Block11808_11840

def screenA213700Rows11840_11904 : List CellEndpoint := screenA213700Rows11840_11872++screenA213700Rows11872_11904
theorem screenA213700Block11840_11904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11840 screenA213700Boundary11904 screenA213700Rows11840_11904 :=
  screenA213700Block11840_11872.append screenA213700Block11872_11904

def screenA213700Rows11776_11904 : List CellEndpoint := screenA213700Rows11776_11840++screenA213700Rows11840_11904
theorem screenA213700Block11776_11904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11776 screenA213700Boundary11904 screenA213700Rows11776_11904 :=
  screenA213700Block11776_11840.append screenA213700Block11840_11904

def screenA213700Rows11904_11968 : List CellEndpoint := screenA213700Rows11904_11936++screenA213700Rows11936_11968
theorem screenA213700Block11904_11968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11904 screenA213700Boundary11968 screenA213700Rows11904_11968 :=
  screenA213700Block11904_11936.append screenA213700Block11936_11968

def screenA213700Rows11968_12032 : List CellEndpoint := screenA213700Rows11968_12000++screenA213700Rows12000_12032
theorem screenA213700Block11968_12032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11968 screenA213700Boundary12032 screenA213700Rows11968_12032 :=
  screenA213700Block11968_12000.append screenA213700Block12000_12032

def screenA213700Rows11904_12032 : List CellEndpoint := screenA213700Rows11904_11968++screenA213700Rows11968_12032
theorem screenA213700Block11904_12032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11904 screenA213700Boundary12032 screenA213700Rows11904_12032 :=
  screenA213700Block11904_11968.append screenA213700Block11968_12032

def screenA213700Rows11776_12032 : List CellEndpoint := screenA213700Rows11776_11904++screenA213700Rows11904_12032
theorem screenA213700Block11776_12032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11776 screenA213700Boundary12032 screenA213700Rows11776_12032 :=
  screenA213700Block11776_11904.append screenA213700Block11904_12032

def screenA213700Rows12032_12096 : List CellEndpoint := screenA213700Rows12032_12064++screenA213700Rows12064_12096
theorem screenA213700Block12032_12096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12032 screenA213700Boundary12096 screenA213700Rows12032_12096 :=
  screenA213700Block12032_12064.append screenA213700Block12064_12096

def screenA213700Rows12096_12160 : List CellEndpoint := screenA213700Rows12096_12128++screenA213700Rows12128_12160
theorem screenA213700Block12096_12160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12096 screenA213700Boundary12160 screenA213700Rows12096_12160 :=
  screenA213700Block12096_12128.append screenA213700Block12128_12160

def screenA213700Rows12032_12160 : List CellEndpoint := screenA213700Rows12032_12096++screenA213700Rows12096_12160
theorem screenA213700Block12032_12160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12032 screenA213700Boundary12160 screenA213700Rows12032_12160 :=
  screenA213700Block12032_12096.append screenA213700Block12096_12160

def screenA213700Rows12160_12224 : List CellEndpoint := screenA213700Rows12160_12192++screenA213700Rows12192_12224
theorem screenA213700Block12160_12224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12160 screenA213700Boundary12224 screenA213700Rows12160_12224 :=
  screenA213700Block12160_12192.append screenA213700Block12192_12224

def screenA213700Rows12224_12288 : List CellEndpoint := screenA213700Rows12224_12256++screenA213700Rows12256_12288
theorem screenA213700Block12224_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12224 screenA213700Boundary12288 screenA213700Rows12224_12288 :=
  screenA213700Block12224_12256.append screenA213700Block12256_12288

def screenA213700Rows12160_12288 : List CellEndpoint := screenA213700Rows12160_12224++screenA213700Rows12224_12288
theorem screenA213700Block12160_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12160 screenA213700Boundary12288 screenA213700Rows12160_12288 :=
  screenA213700Block12160_12224.append screenA213700Block12224_12288

def screenA213700Rows12032_12288 : List CellEndpoint := screenA213700Rows12032_12160++screenA213700Rows12160_12288
theorem screenA213700Block12032_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12032 screenA213700Boundary12288 screenA213700Rows12032_12288 :=
  screenA213700Block12032_12160.append screenA213700Block12160_12288

def screenA213700Rows11776_12288 : List CellEndpoint := screenA213700Rows11776_12032++screenA213700Rows12032_12288
theorem screenA213700Block11776_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11776 screenA213700Boundary12288 screenA213700Rows11776_12288 :=
  screenA213700Block11776_12032.append screenA213700Block12032_12288

end V8.RealModel.ScreenGrid

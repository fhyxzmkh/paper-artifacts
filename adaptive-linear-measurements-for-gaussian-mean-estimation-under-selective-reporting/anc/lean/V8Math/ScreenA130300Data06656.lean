import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows06656_06688 : List CellEndpoint := [
  ⟨3562888,3842005⟩,
  ⟨3562809,3841931⟩,
  ⟨3562730,3841857⟩,
  ⟨3562651,3841784⟩,
  ⟨3562571,3841710⟩,
  ⟨3562492,3841636⟩,
  ⟨3562413,3841563⟩,
  ⟨3562334,3841489⟩,
  ⟨3562255,3841415⟩,
  ⟨3562176,3841342⟩,
  ⟨3562097,3841268⟩,
  ⟨3562018,3841194⟩,
  ⟨3561939,3841121⟩,
  ⟨3561859,3841047⟩,
  ⟨3561780,3840973⟩,
  ⟨3561701,3840900⟩,
  ⟨3561622,3840826⟩,
  ⟨3561543,3840753⟩,
  ⟨3561464,3840679⟩,
  ⟨3561385,3840606⟩,
  ⟨3561306,3840532⟩,
  ⟨3561227,3840459⟩,
  ⟨3561148,3840385⟩,
  ⟨3561069,3840311⟩,
  ⟨3560990,3840238⟩,
  ⟨3560911,3840164⟩,
  ⟨3560832,3840091⟩,
  ⟨3560754,3840018⟩,
  ⟨3560675,3839944⟩,
  ⟨3560596,3839871⟩,
  ⟨3560517,3839797⟩,
  ⟨3560438,3839724⟩
]

theorem screenA130300Block06656_06688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06656 screenA130300Boundary06688 screenA130300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6656 screenA130300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06688_06720 : List CellEndpoint := [
  ⟨3560359,3839650⟩,
  ⟨3560280,3839577⟩,
  ⟨3560201,3839503⟩,
  ⟨3560122,3839430⟩,
  ⟨3560044,3839357⟩,
  ⟨3559965,3839283⟩,
  ⟨3559886,3839210⟩,
  ⟨3559807,3839137⟩,
  ⟨3559728,3839063⟩,
  ⟨3559650,3838990⟩,
  ⟨3559571,3838917⟩,
  ⟨3559492,3838843⟩,
  ⟨3559413,3838770⟩,
  ⟨3559334,3838697⟩,
  ⟨3559256,3838623⟩,
  ⟨3559177,3838550⟩,
  ⟨3559098,3838477⟩,
  ⟨3559020,3838404⟩,
  ⟨3558941,3838330⟩,
  ⟨3558862,3838257⟩,
  ⟨3558783,3838184⟩,
  ⟨3558705,3838111⟩,
  ⟨3558626,3838037⟩,
  ⟨3558547,3837964⟩,
  ⟨3558469,3837891⟩,
  ⟨3558390,3837818⟩,
  ⟨3558312,3837745⟩,
  ⟨3558233,3837671⟩,
  ⟨3558154,3837598⟩,
  ⟨3558076,3837525⟩,
  ⟨3557997,3837452⟩,
  ⟨3557919,3837379⟩
]

theorem screenA130300Block06688_06720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06688 screenA130300Boundary06720 screenA130300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6688 screenA130300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06720_06752 : List CellEndpoint := [
  ⟨3557840,3837306⟩,
  ⟨3557761,3837233⟩,
  ⟨3557683,3837160⟩,
  ⟨3557604,3837086⟩,
  ⟨3557526,3837013⟩,
  ⟨3557447,3836940⟩,
  ⟨3557369,3836867⟩,
  ⟨3557290,3836794⟩,
  ⟨3557212,3836721⟩,
  ⟨3557133,3836648⟩,
  ⟨3557055,3836575⟩,
  ⟨3556976,3836502⟩,
  ⟨3556898,3836429⟩,
  ⟨3556820,3836356⟩,
  ⟨3556741,3836283⟩,
  ⟨3556663,3836210⟩,
  ⟨3556584,3836137⟩,
  ⟨3556506,3836064⟩,
  ⟨3556428,3835991⟩,
  ⟨3556349,3835918⟩,
  ⟨3556271,3835845⟩,
  ⟨3556192,3835773⟩,
  ⟨3556114,3835700⟩,
  ⟨3556036,3835627⟩,
  ⟨3555957,3835554⟩,
  ⟨3555879,3835481⟩,
  ⟨3555801,3835408⟩,
  ⟨3555723,3835335⟩,
  ⟨3555644,3835262⟩,
  ⟨3555566,3835190⟩,
  ⟨3555488,3835117⟩,
  ⟨3555409,3835044⟩
]

theorem screenA130300Block06720_06752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06720 screenA130300Boundary06752 screenA130300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6720 screenA130300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06752_06784 : List CellEndpoint := [
  ⟨3555331,3834971⟩,
  ⟨3555253,3834898⟩,
  ⟨3555175,3834826⟩,
  ⟨3555096,3834753⟩,
  ⟨3555018,3834680⟩,
  ⟨3554940,3834607⟩,
  ⟨3554862,3834534⟩,
  ⟨3554784,3834462⟩,
  ⟨3554706,3834389⟩,
  ⟨3554627,3834316⟩,
  ⟨3554549,3834244⟩,
  ⟨3554471,3834171⟩,
  ⟨3554393,3834098⟩,
  ⟨3554315,3834025⟩,
  ⟨3554237,3833953⟩,
  ⟨3554159,3833880⟩,
  ⟨3554080,3833807⟩,
  ⟨3554002,3833735⟩,
  ⟨3553924,3833662⟩,
  ⟨3553846,3833590⟩,
  ⟨3553768,3833517⟩,
  ⟨3553690,3833444⟩,
  ⟨3553612,3833372⟩,
  ⟨3553534,3833299⟩,
  ⟨3553456,3833227⟩,
  ⟨3553378,3833154⟩,
  ⟨3553300,3833081⟩,
  ⟨3553222,3833009⟩,
  ⟨3553144,3832936⟩,
  ⟨3553066,3832864⟩,
  ⟨3552988,3832791⟩,
  ⟨3552910,3832719⟩
]

theorem screenA130300Block06752_06784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06752 screenA130300Boundary06784 screenA130300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6752 screenA130300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06784_06816 : List CellEndpoint := [
  ⟨3552832,3832646⟩,
  ⟨3552754,3832574⟩,
  ⟨3552677,3832501⟩,
  ⟨3552599,3832429⟩,
  ⟨3552521,3832356⟩,
  ⟨3552443,3832284⟩,
  ⟨3552365,3832211⟩,
  ⟨3552287,3832139⟩,
  ⟨3552209,3832067⟩,
  ⟨3552131,3831994⟩,
  ⟨3552054,3831922⟩,
  ⟨3551976,3831849⟩,
  ⟨3551898,3831777⟩,
  ⟨3551820,3831705⟩,
  ⟨3551742,3831632⟩,
  ⟨3551664,3831560⟩,
  ⟨3551587,3831487⟩,
  ⟨3551509,3831415⟩,
  ⟨3551431,3831343⟩,
  ⟨3551353,3831270⟩,
  ⟨3551276,3831198⟩,
  ⟨3551198,3831126⟩,
  ⟨3551120,3831054⟩,
  ⟨3551042,3830981⟩,
  ⟨3550965,3830909⟩,
  ⟨3550887,3830837⟩,
  ⟨3550809,3830764⟩,
  ⟨3550732,3830692⟩,
  ⟨3550654,3830620⟩,
  ⟨3550576,3830548⟩,
  ⟨3550499,3830475⟩,
  ⟨3550421,3830403⟩
]

theorem screenA130300Block06784_06816 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06784 screenA130300Boundary06816 screenA130300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6784 screenA130300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06816_06848 : List CellEndpoint := [
  ⟨3550343,3830331⟩,
  ⟨3550266,3830259⟩,
  ⟨3550188,3830187⟩,
  ⟨3550111,3830114⟩,
  ⟨3550033,3830042⟩,
  ⟨3549955,3829970⟩,
  ⟨3549878,3829898⟩,
  ⟨3549800,3829826⟩,
  ⟨3549723,3829754⟩,
  ⟨3549645,3829682⟩,
  ⟨3549568,3829610⟩,
  ⟨3549490,3829537⟩,
  ⟨3549413,3829465⟩,
  ⟨3549335,3829393⟩,
  ⟨3549258,3829321⟩,
  ⟨3549180,3829249⟩,
  ⟨3549103,3829177⟩,
  ⟨3549025,3829105⟩,
  ⟨3548948,3829033⟩,
  ⟨3548870,3828961⟩,
  ⟨3548793,3828889⟩,
  ⟨3548715,3828817⟩,
  ⟨3548638,3828745⟩,
  ⟨3548561,3828673⟩,
  ⟨3548483,3828601⟩,
  ⟨3548406,3828529⟩,
  ⟨3548328,3828457⟩,
  ⟨3548251,3828385⟩,
  ⟨3548174,3828313⟩,
  ⟨3548096,3828241⟩,
  ⟨3548019,3828169⟩,
  ⟨3547942,3828097⟩
]

theorem screenA130300Block06816_06848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06816 screenA130300Boundary06848 screenA130300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6816 screenA130300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06848_06880 : List CellEndpoint := [
  ⟨3547864,3828025⟩,
  ⟨3547787,3827954⟩,
  ⟨3547710,3827882⟩,
  ⟨3547632,3827810⟩,
  ⟨3547555,3827738⟩,
  ⟨3547478,3827666⟩,
  ⟨3547401,3827594⟩,
  ⟨3547323,3827522⟩,
  ⟨3547246,3827451⟩,
  ⟨3547169,3827379⟩,
  ⟨3547092,3827307⟩,
  ⟨3547014,3827235⟩,
  ⟨3546937,3827163⟩,
  ⟨3546860,3827092⟩,
  ⟨3546783,3827020⟩,
  ⟨3546706,3826948⟩,
  ⟨3546628,3826876⟩,
  ⟨3546551,3826804⟩,
  ⟨3546474,3826733⟩,
  ⟨3546397,3826661⟩,
  ⟨3546320,3826589⟩,
  ⟨3546243,3826518⟩,
  ⟨3546166,3826446⟩,
  ⟨3546089,3826374⟩,
  ⟨3546011,3826303⟩,
  ⟨3545934,3826231⟩,
  ⟨3545857,3826159⟩,
  ⟨3545780,3826088⟩,
  ⟨3545703,3826016⟩,
  ⟨3545626,3825944⟩,
  ⟨3545549,3825873⟩,
  ⟨3545472,3825801⟩
]

theorem screenA130300Block06848_06880 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06848 screenA130300Boundary06880 screenA130300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6848 screenA130300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06880_06912 : List CellEndpoint := [
  ⟨3545395,3825729⟩,
  ⟨3545318,3825658⟩,
  ⟨3545241,3825586⟩,
  ⟨3545164,3825515⟩,
  ⟨3545087,3825443⟩,
  ⟨3545010,3825371⟩,
  ⟨3544933,3825300⟩,
  ⟨3544856,3825228⟩,
  ⟨3544779,3825157⟩,
  ⟨3544702,3825085⟩,
  ⟨3544625,3825014⟩,
  ⟨3544548,3824942⟩,
  ⟨3544472,3824871⟩,
  ⟨3544395,3824799⟩,
  ⟨3544318,3824728⟩,
  ⟨3544241,3824656⟩,
  ⟨3544164,3824585⟩,
  ⟨3544087,3824513⟩,
  ⟨3544010,3824442⟩,
  ⟨3543933,3824371⟩,
  ⟨3543857,3824299⟩,
  ⟨3543780,3824228⟩,
  ⟨3543703,3824156⟩,
  ⟨3543626,3824085⟩,
  ⟨3543549,3824013⟩,
  ⟨3543473,3823942⟩,
  ⟨3543396,3823871⟩,
  ⟨3543319,3823799⟩,
  ⟨3543242,3823728⟩,
  ⟨3543166,3823657⟩,
  ⟨3543089,3823585⟩,
  ⟨3543012,3823514⟩
]

theorem screenA130300Block06880_06912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06880 screenA130300Boundary06912 screenA130300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6880 screenA130300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06912_06944 : List CellEndpoint := [
  ⟨3542935,3823443⟩,
  ⟨3542859,3823371⟩,
  ⟨3542782,3823300⟩,
  ⟨3542705,3823229⟩,
  ⟨3542629,3823158⟩,
  ⟨3542552,3823086⟩,
  ⟨3542475,3823015⟩,
  ⟨3542399,3822944⟩,
  ⟨3542322,3822873⟩,
  ⟨3542245,3822801⟩,
  ⟨3542169,3822730⟩,
  ⟨3542092,3822659⟩,
  ⟨3542016,3822588⟩,
  ⟨3541939,3822516⟩,
  ⟨3541862,3822445⟩,
  ⟨3541786,3822374⟩,
  ⟨3541709,3822303⟩,
  ⟨3541633,3822232⟩,
  ⟨3541556,3822161⟩,
  ⟨3541480,3822089⟩,
  ⟨3541403,3822018⟩,
  ⟨3541326,3821947⟩,
  ⟨3541250,3821876⟩,
  ⟨3541173,3821805⟩,
  ⟨3541097,3821734⟩,
  ⟨3541020,3821663⟩,
  ⟨3540944,3821592⟩,
  ⟨3540867,3821521⟩,
  ⟨3540791,3821450⟩,
  ⟨3540715,3821379⟩,
  ⟨3540638,3821307⟩,
  ⟨3540562,3821236⟩
]

theorem screenA130300Block06912_06944 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06912 screenA130300Boundary06944 screenA130300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6912 screenA130300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06944_06976 : List CellEndpoint := [
  ⟨3540485,3821165⟩,
  ⟨3540409,3821094⟩,
  ⟨3540332,3821023⟩,
  ⟨3540256,3820952⟩,
  ⟨3540180,3820881⟩,
  ⟨3540103,3820810⟩,
  ⟨3540027,3820739⟩,
  ⟨3539951,3820668⟩,
  ⟨3539874,3820598⟩,
  ⟨3539798,3820527⟩,
  ⟨3539722,3820456⟩,
  ⟨3539645,3820385⟩,
  ⟨3539569,3820314⟩,
  ⟨3539493,3820243⟩,
  ⟨3539416,3820172⟩,
  ⟨3539340,3820101⟩,
  ⟨3539264,3820030⟩,
  ⟨3539187,3819959⟩,
  ⟨3539111,3819888⟩,
  ⟨3539035,3819818⟩,
  ⟨3538959,3819747⟩,
  ⟨3538882,3819676⟩,
  ⟨3538806,3819605⟩,
  ⟨3538730,3819534⟩,
  ⟨3538654,3819464⟩,
  ⟨3538578,3819393⟩,
  ⟨3538502,3819322⟩,
  ⟨3538425,3819251⟩,
  ⟨3538349,3819180⟩,
  ⟨3538273,3819110⟩,
  ⟨3538197,3819039⟩,
  ⟨3538121,3818968⟩
]

theorem screenA130300Block06944_06976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06944 screenA130300Boundary06976 screenA130300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6944 screenA130300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06976_07008 : List CellEndpoint := [
  ⟨3538045,3818897⟩,
  ⟨3537969,3818827⟩,
  ⟨3537892,3818756⟩,
  ⟨3537816,3818685⟩,
  ⟨3537740,3818615⟩,
  ⟨3537664,3818544⟩,
  ⟨3537588,3818473⟩,
  ⟨3537512,3818402⟩,
  ⟨3537436,3818332⟩,
  ⟨3537360,3818261⟩,
  ⟨3537284,3818190⟩,
  ⟨3537208,3818120⟩,
  ⟨3537132,3818049⟩,
  ⟨3537056,3817979⟩,
  ⟨3536980,3817908⟩,
  ⟨3536904,3817837⟩,
  ⟨3536828,3817767⟩,
  ⟨3536752,3817696⟩,
  ⟨3536676,3817626⟩,
  ⟨3536600,3817555⟩,
  ⟨3536524,3817484⟩,
  ⟨3536448,3817414⟩,
  ⟨3536372,3817343⟩,
  ⟨3536296,3817273⟩,
  ⟨3536220,3817202⟩,
  ⟨3536144,3817132⟩,
  ⟨3536069,3817061⟩,
  ⟨3535993,3816991⟩,
  ⟨3535917,3816920⟩,
  ⟨3535841,3816850⟩,
  ⟨3535765,3816779⟩,
  ⟨3535689,3816709⟩
]

theorem screenA130300Block06976_07008 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06976 screenA130300Boundary07008 screenA130300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 6976 screenA130300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07008_07040 : List CellEndpoint := [
  ⟨3535613,3816638⟩,
  ⟨3535538,3816568⟩,
  ⟨3535462,3816498⟩,
  ⟨3535386,3816427⟩,
  ⟨3535310,3816357⟩,
  ⟨3535234,3816286⟩,
  ⟨3535159,3816216⟩,
  ⟨3535083,3816146⟩,
  ⟨3535007,3816075⟩,
  ⟨3534931,3816005⟩,
  ⟨3534856,3815934⟩,
  ⟨3534780,3815864⟩,
  ⟨3534704,3815794⟩,
  ⟨3534628,3815723⟩,
  ⟨3534553,3815653⟩,
  ⟨3534477,3815583⟩,
  ⟨3534401,3815512⟩,
  ⟨3534326,3815442⟩,
  ⟨3534250,3815372⟩,
  ⟨3534174,3815302⟩,
  ⟨3534099,3815231⟩,
  ⟨3534023,3815161⟩,
  ⟨3533947,3815091⟩,
  ⟨3533872,3815021⟩,
  ⟨3533796,3814950⟩,
  ⟨3533721,3814880⟩,
  ⟨3533645,3814810⟩,
  ⟨3533569,3814740⟩,
  ⟨3533494,3814669⟩,
  ⟨3533418,3814599⟩,
  ⟨3533343,3814529⟩,
  ⟨3533267,3814459⟩
]

theorem screenA130300Block07008_07040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07008 screenA130300Boundary07040 screenA130300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7008 screenA130300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07040_07072 : List CellEndpoint := [
  ⟨3533192,3814389⟩,
  ⟨3533116,3814319⟩,
  ⟨3533040,3814248⟩,
  ⟨3532965,3814178⟩,
  ⟨3532889,3814108⟩,
  ⟨3532814,3814038⟩,
  ⟨3532738,3813968⟩,
  ⟨3532663,3813898⟩,
  ⟨3532587,3813828⟩,
  ⟨3532512,3813758⟩,
  ⟨3532437,3813688⟩,
  ⟨3532361,3813617⟩,
  ⟨3532286,3813547⟩,
  ⟨3532210,3813477⟩,
  ⟨3532135,3813407⟩,
  ⟨3532059,3813337⟩,
  ⟨3531984,3813267⟩,
  ⟨3531909,3813197⟩,
  ⟨3531833,3813127⟩,
  ⟨3531758,3813057⟩,
  ⟨3531682,3812987⟩,
  ⟨3531607,3812917⟩,
  ⟨3531532,3812847⟩,
  ⟨3531456,3812777⟩,
  ⟨3531381,3812707⟩,
  ⟨3531306,3812637⟩,
  ⟨3531230,3812567⟩,
  ⟨3531155,3812498⟩,
  ⟨3531080,3812428⟩,
  ⟨3531005,3812358⟩,
  ⟨3530929,3812288⟩,
  ⟨3530854,3812218⟩
]

theorem screenA130300Block07040_07072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07040 screenA130300Boundary07072 screenA130300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7040 screenA130300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07072_07104 : List CellEndpoint := [
  ⟨3530779,3812148⟩,
  ⟨3530703,3812078⟩,
  ⟨3530628,3812008⟩,
  ⟨3530553,3811938⟩,
  ⟨3530478,3811869⟩,
  ⟨3530403,3811799⟩,
  ⟨3530327,3811729⟩,
  ⟨3530252,3811659⟩,
  ⟨3530177,3811589⟩,
  ⟨3530102,3811519⟩,
  ⟨3530027,3811450⟩,
  ⟨3529951,3811380⟩,
  ⟨3529876,3811310⟩,
  ⟨3529801,3811240⟩,
  ⟨3529726,3811170⟩,
  ⟨3529651,3811101⟩,
  ⟨3529576,3811031⟩,
  ⟨3529501,3810961⟩,
  ⟨3529426,3810892⟩,
  ⟨3529350,3810822⟩,
  ⟨3529275,3810752⟩,
  ⟨3529200,3810682⟩,
  ⟨3529125,3810613⟩,
  ⟨3529050,3810543⟩,
  ⟨3528975,3810473⟩,
  ⟨3528900,3810404⟩,
  ⟨3528825,3810334⟩,
  ⟨3528750,3810264⟩,
  ⟨3528675,3810195⟩,
  ⟨3528600,3810125⟩,
  ⟨3528525,3810055⟩,
  ⟨3528450,3809986⟩
]

theorem screenA130300Block07072_07104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07072 screenA130300Boundary07104 screenA130300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7072 screenA130300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07104_07136 : List CellEndpoint := [
  ⟨3528375,3809916⟩,
  ⟨3528300,3809847⟩,
  ⟨3528225,3809777⟩,
  ⟨3528150,3809707⟩,
  ⟨3528075,3809638⟩,
  ⟨3528000,3809568⟩,
  ⟨3527925,3809499⟩,
  ⟨3527851,3809429⟩,
  ⟨3527776,3809360⟩,
  ⟨3527701,3809290⟩,
  ⟨3527626,3809221⟩,
  ⟨3527551,3809151⟩,
  ⟨3527476,3809082⟩,
  ⟨3527401,3809012⟩,
  ⟨3527326,3808943⟩,
  ⟨3527252,3808873⟩,
  ⟨3527177,3808804⟩,
  ⟨3527102,3808734⟩,
  ⟨3527027,3808665⟩,
  ⟨3526952,3808595⟩,
  ⟨3526878,3808526⟩,
  ⟨3526803,3808456⟩,
  ⟨3526728,3808387⟩,
  ⟨3526653,3808318⟩,
  ⟨3526578,3808248⟩,
  ⟨3526504,3808179⟩,
  ⟨3526429,3808109⟩,
  ⟨3526354,3808040⟩,
  ⟨3526279,3807971⟩,
  ⟨3526205,3807901⟩,
  ⟨3526130,3807832⟩,
  ⟨3526055,3807763⟩
]

theorem screenA130300Block07104_07136 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07104 screenA130300Boundary07136 screenA130300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7104 screenA130300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07136_07168 : List CellEndpoint := [
  ⟨3525981,3807693⟩,
  ⟨3525906,3807624⟩,
  ⟨3525831,3807555⟩,
  ⟨3525757,3807485⟩,
  ⟨3525682,3807416⟩,
  ⟨3525607,3807347⟩,
  ⟨3525533,3807277⟩,
  ⟨3525458,3807208⟩,
  ⟨3525383,3807139⟩,
  ⟨3525309,3807070⟩,
  ⟨3525234,3807000⟩,
  ⟨3525160,3806931⟩,
  ⟨3525085,3806862⟩,
  ⟨3525010,3806793⟩,
  ⟨3524936,3806724⟩,
  ⟨3524861,3806654⟩,
  ⟨3524787,3806585⟩,
  ⟨3524712,3806516⟩,
  ⟨3524638,3806447⟩,
  ⟨3524563,3806378⟩,
  ⟨3524489,3806308⟩,
  ⟨3524414,3806239⟩,
  ⟨3524340,3806170⟩,
  ⟨3524265,3806101⟩,
  ⟨3524191,3806032⟩,
  ⟨3524116,3805963⟩,
  ⟨3524042,3805894⟩,
  ⟨3523967,3805825⟩,
  ⟨3523893,3805755⟩,
  ⟨3523818,3805686⟩,
  ⟨3523744,3805617⟩,
  ⟨3523670,3805548⟩
]

theorem screenA130300Block07136_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07136 screenA130300Boundary07168 screenA130300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7136 screenA130300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows06656_06720 : List CellEndpoint := screenA130300Rows06656_06688++screenA130300Rows06688_06720
theorem screenA130300Block06656_06720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06656 screenA130300Boundary06720 screenA130300Rows06656_06720 :=
  screenA130300Block06656_06688.append screenA130300Block06688_06720

def screenA130300Rows06720_06784 : List CellEndpoint := screenA130300Rows06720_06752++screenA130300Rows06752_06784
theorem screenA130300Block06720_06784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06720 screenA130300Boundary06784 screenA130300Rows06720_06784 :=
  screenA130300Block06720_06752.append screenA130300Block06752_06784

def screenA130300Rows06656_06784 : List CellEndpoint := screenA130300Rows06656_06720++screenA130300Rows06720_06784
theorem screenA130300Block06656_06784 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06656 screenA130300Boundary06784 screenA130300Rows06656_06784 :=
  screenA130300Block06656_06720.append screenA130300Block06720_06784

def screenA130300Rows06784_06848 : List CellEndpoint := screenA130300Rows06784_06816++screenA130300Rows06816_06848
theorem screenA130300Block06784_06848 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06784 screenA130300Boundary06848 screenA130300Rows06784_06848 :=
  screenA130300Block06784_06816.append screenA130300Block06816_06848

def screenA130300Rows06848_06912 : List CellEndpoint := screenA130300Rows06848_06880++screenA130300Rows06880_06912
theorem screenA130300Block06848_06912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06848 screenA130300Boundary06912 screenA130300Rows06848_06912 :=
  screenA130300Block06848_06880.append screenA130300Block06880_06912

def screenA130300Rows06784_06912 : List CellEndpoint := screenA130300Rows06784_06848++screenA130300Rows06848_06912
theorem screenA130300Block06784_06912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06784 screenA130300Boundary06912 screenA130300Rows06784_06912 :=
  screenA130300Block06784_06848.append screenA130300Block06848_06912

def screenA130300Rows06656_06912 : List CellEndpoint := screenA130300Rows06656_06784++screenA130300Rows06784_06912
theorem screenA130300Block06656_06912 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06656 screenA130300Boundary06912 screenA130300Rows06656_06912 :=
  screenA130300Block06656_06784.append screenA130300Block06784_06912

def screenA130300Rows06912_06976 : List CellEndpoint := screenA130300Rows06912_06944++screenA130300Rows06944_06976
theorem screenA130300Block06912_06976 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06912 screenA130300Boundary06976 screenA130300Rows06912_06976 :=
  screenA130300Block06912_06944.append screenA130300Block06944_06976

def screenA130300Rows06976_07040 : List CellEndpoint := screenA130300Rows06976_07008++screenA130300Rows07008_07040
theorem screenA130300Block06976_07040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06976 screenA130300Boundary07040 screenA130300Rows06976_07040 :=
  screenA130300Block06976_07008.append screenA130300Block07008_07040

def screenA130300Rows06912_07040 : List CellEndpoint := screenA130300Rows06912_06976++screenA130300Rows06976_07040
theorem screenA130300Block06912_07040 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06912 screenA130300Boundary07040 screenA130300Rows06912_07040 :=
  screenA130300Block06912_06976.append screenA130300Block06976_07040

def screenA130300Rows07040_07104 : List CellEndpoint := screenA130300Rows07040_07072++screenA130300Rows07072_07104
theorem screenA130300Block07040_07104 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07040 screenA130300Boundary07104 screenA130300Rows07040_07104 :=
  screenA130300Block07040_07072.append screenA130300Block07072_07104

def screenA130300Rows07104_07168 : List CellEndpoint := screenA130300Rows07104_07136++screenA130300Rows07136_07168
theorem screenA130300Block07104_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07104 screenA130300Boundary07168 screenA130300Rows07104_07168 :=
  screenA130300Block07104_07136.append screenA130300Block07136_07168

def screenA130300Rows07040_07168 : List CellEndpoint := screenA130300Rows07040_07104++screenA130300Rows07104_07168
theorem screenA130300Block07040_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07040 screenA130300Boundary07168 screenA130300Rows07040_07168 :=
  screenA130300Block07040_07104.append screenA130300Block07104_07168

def screenA130300Rows06912_07168 : List CellEndpoint := screenA130300Rows06912_07040++screenA130300Rows07040_07168
theorem screenA130300Block06912_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06912 screenA130300Boundary07168 screenA130300Rows06912_07168 :=
  screenA130300Block06912_07040.append screenA130300Block07040_07168

def screenA130300Rows06656_07168 : List CellEndpoint := screenA130300Rows06656_06912++screenA130300Rows06912_07168
theorem screenA130300Block06656_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06656 screenA130300Boundary07168 screenA130300Rows06656_07168 :=
  screenA130300Block06656_06912.append screenA130300Block06912_07168

end V8.RealModel.ScreenGrid

import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows06656_06688 : List CellEndpoint := [
  ⟨3551885,3831767⟩,
  ⟨3551806,3831693⟩,
  ⟨3551726,3831619⟩,
  ⟨3551647,3831545⟩,
  ⟨3551567,3831471⟩,
  ⟨3551488,3831397⟩,
  ⟨3551409,3831323⟩,
  ⟨3551329,3831250⟩,
  ⟨3551250,3831176⟩,
  ⟨3551171,3831102⟩,
  ⟨3551091,3831028⟩,
  ⟨3551012,3830954⟩,
  ⟨3550933,3830880⟩,
  ⟨3550853,3830807⟩,
  ⟨3550774,3830733⟩,
  ⟨3550695,3830659⟩,
  ⟨3550615,3830585⟩,
  ⟨3550536,3830512⟩,
  ⟨3550457,3830438⟩,
  ⟨3550377,3830364⟩,
  ⟨3550298,3830290⟩,
  ⟨3550219,3830217⟩,
  ⟨3550140,3830143⟩,
  ⟨3550060,3830069⟩,
  ⟨3549981,3829996⟩,
  ⟨3549902,3829922⟩,
  ⟨3549823,3829848⟩,
  ⟨3549744,3829775⟩,
  ⟨3549664,3829701⟩,
  ⟨3549585,3829627⟩,
  ⟨3549506,3829554⟩,
  ⟨3549427,3829480⟩
]

theorem screenA125000Block06656_06688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06656 screenA125000Boundary06688 screenA125000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6656 screenA125000Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06688_06720 : List CellEndpoint := [
  ⟨3549348,3829407⟩,
  ⟨3549269,3829333⟩,
  ⟨3549190,3829259⟩,
  ⟨3549110,3829186⟩,
  ⟨3549031,3829112⟩,
  ⟨3548952,3829039⟩,
  ⟨3548873,3828965⟩,
  ⟨3548794,3828892⟩,
  ⟨3548715,3828818⟩,
  ⟨3548636,3828745⟩,
  ⟨3548557,3828671⟩,
  ⟨3548478,3828598⟩,
  ⟨3548399,3828524⟩,
  ⟨3548320,3828451⟩,
  ⟨3548241,3828377⟩,
  ⟨3548162,3828304⟩,
  ⟨3548083,3828230⟩,
  ⟨3548004,3828157⟩,
  ⟨3547925,3828083⟩,
  ⟨3547846,3828010⟩,
  ⟨3547767,3827937⟩,
  ⟨3547688,3827863⟩,
  ⟨3547609,3827790⟩,
  ⟨3547530,3827716⟩,
  ⟨3547451,3827643⟩,
  ⟨3547373,3827570⟩,
  ⟨3547294,3827496⟩,
  ⟨3547215,3827423⟩,
  ⟨3547136,3827350⟩,
  ⟨3547057,3827276⟩,
  ⟨3546978,3827203⟩,
  ⟨3546899,3827130⟩
]

theorem screenA125000Block06688_06720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06688 screenA125000Boundary06720 screenA125000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6688 screenA125000Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06720_06752 : List CellEndpoint := [
  ⟨3546821,3827056⟩,
  ⟨3546742,3826983⟩,
  ⟨3546663,3826910⟩,
  ⟨3546584,3826837⟩,
  ⟨3546505,3826763⟩,
  ⟨3546427,3826690⟩,
  ⟨3546348,3826617⟩,
  ⟨3546269,3826544⟩,
  ⟨3546190,3826470⟩,
  ⟨3546112,3826397⟩,
  ⟨3546033,3826324⟩,
  ⟨3545954,3826251⟩,
  ⟨3545876,3826178⟩,
  ⟨3545797,3826104⟩,
  ⟨3545718,3826031⟩,
  ⟨3545640,3825958⟩,
  ⟨3545561,3825885⟩,
  ⟨3545482,3825812⟩,
  ⟨3545404,3825739⟩,
  ⟨3545325,3825666⟩,
  ⟨3545246,3825593⟩,
  ⟨3545168,3825520⟩,
  ⟨3545089,3825446⟩,
  ⟨3545011,3825373⟩,
  ⟨3544932,3825300⟩,
  ⟨3544853,3825227⟩,
  ⟨3544775,3825154⟩,
  ⟨3544696,3825081⟩,
  ⟨3544618,3825008⟩,
  ⟨3544539,3824935⟩,
  ⟨3544461,3824862⟩,
  ⟨3544382,3824789⟩
]

theorem screenA125000Block06720_06752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06720 screenA125000Boundary06752 screenA125000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6720 screenA125000Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06752_06784 : List CellEndpoint := [
  ⟨3544304,3824716⟩,
  ⟨3544225,3824643⟩,
  ⟨3544147,3824570⟩,
  ⟨3544068,3824497⟩,
  ⟨3543990,3824424⟩,
  ⟨3543911,3824351⟩,
  ⟨3543833,3824278⟩,
  ⟨3543754,3824206⟩,
  ⟨3543676,3824133⟩,
  ⟨3543598,3824060⟩,
  ⟨3543519,3823987⟩,
  ⟨3543441,3823914⟩,
  ⟨3543362,3823841⟩,
  ⟨3543284,3823768⟩,
  ⟨3543206,3823695⟩,
  ⟨3543127,3823623⟩,
  ⟨3543049,3823550⟩,
  ⟨3542971,3823477⟩,
  ⟨3542892,3823404⟩,
  ⟨3542814,3823331⟩,
  ⟨3542736,3823258⟩,
  ⟨3542657,3823186⟩,
  ⟨3542579,3823113⟩,
  ⟨3542501,3823040⟩,
  ⟨3542423,3822967⟩,
  ⟨3542344,3822895⟩,
  ⟨3542266,3822822⟩,
  ⟨3542188,3822749⟩,
  ⟨3542110,3822676⟩,
  ⟨3542031,3822604⟩,
  ⟨3541953,3822531⟩,
  ⟨3541875,3822458⟩
]

theorem screenA125000Block06752_06784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06752 screenA125000Boundary06784 screenA125000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6752 screenA125000Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06784_06816 : List CellEndpoint := [
  ⟨3541797,3822386⟩,
  ⟨3541718,3822313⟩,
  ⟨3541640,3822240⟩,
  ⟨3541562,3822168⟩,
  ⟨3541484,3822095⟩,
  ⟨3541406,3822022⟩,
  ⟨3541328,3821950⟩,
  ⟨3541250,3821877⟩,
  ⟨3541171,3821805⟩,
  ⟨3541093,3821732⟩,
  ⟨3541015,3821659⟩,
  ⟨3540937,3821587⟩,
  ⟨3540859,3821514⟩,
  ⟨3540781,3821442⟩,
  ⟨3540703,3821369⟩,
  ⟨3540625,3821297⟩,
  ⟨3540547,3821224⟩,
  ⟨3540469,3821152⟩,
  ⟨3540391,3821079⟩,
  ⟨3540313,3821007⟩,
  ⟨3540235,3820934⟩,
  ⟨3540157,3820862⟩,
  ⟨3540079,3820789⟩,
  ⟨3540001,3820717⟩,
  ⟨3539923,3820644⟩,
  ⟨3539845,3820572⟩,
  ⟨3539767,3820499⟩,
  ⟨3539689,3820427⟩,
  ⟨3539611,3820354⟩,
  ⟨3539533,3820282⟩,
  ⟨3539455,3820210⟩,
  ⟨3539377,3820137⟩
]

theorem screenA125000Block06784_06816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06784 screenA125000Boundary06816 screenA125000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6784 screenA125000Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06816_06848 : List CellEndpoint := [
  ⟨3539299,3820065⟩,
  ⟨3539222,3819993⟩,
  ⟨3539144,3819920⟩,
  ⟨3539066,3819848⟩,
  ⟨3538988,3819776⟩,
  ⟨3538910,3819703⟩,
  ⟨3538832,3819631⟩,
  ⟨3538755,3819559⟩,
  ⟨3538677,3819486⟩,
  ⟨3538599,3819414⟩,
  ⟨3538521,3819342⟩,
  ⟨3538443,3819269⟩,
  ⟨3538366,3819197⟩,
  ⟨3538288,3819125⟩,
  ⟨3538210,3819053⟩,
  ⟨3538132,3818980⟩,
  ⟨3538055,3818908⟩,
  ⟨3537977,3818836⟩,
  ⟨3537899,3818764⟩,
  ⟨3537822,3818692⟩,
  ⟨3537744,3818619⟩,
  ⟨3537666,3818547⟩,
  ⟨3537588,3818475⟩,
  ⟨3537511,3818403⟩,
  ⟨3537433,3818331⟩,
  ⟨3537355,3818259⟩,
  ⟨3537278,3818186⟩,
  ⟨3537200,3818114⟩,
  ⟨3537123,3818042⟩,
  ⟨3537045,3817970⟩,
  ⟨3536967,3817898⟩,
  ⟨3536890,3817826⟩
]

theorem screenA125000Block06816_06848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06816 screenA125000Boundary06848 screenA125000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6816 screenA125000Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06848_06880 : List CellEndpoint := [
  ⟨3536812,3817754⟩,
  ⟨3536735,3817682⟩,
  ⟨3536657,3817610⟩,
  ⟨3536580,3817538⟩,
  ⟨3536502,3817466⟩,
  ⟨3536424,3817394⟩,
  ⟨3536347,3817322⟩,
  ⟨3536269,3817249⟩,
  ⟨3536192,3817177⟩,
  ⟨3536114,3817105⟩,
  ⟨3536037,3817034⟩,
  ⟨3535960,3816962⟩,
  ⟨3535882,3816890⟩,
  ⟨3535805,3816818⟩,
  ⟨3535727,3816746⟩,
  ⟨3535650,3816674⟩,
  ⟨3535572,3816602⟩,
  ⟨3535495,3816530⟩,
  ⟨3535417,3816458⟩,
  ⟨3535340,3816386⟩,
  ⟨3535263,3816314⟩,
  ⟨3535185,3816242⟩,
  ⟨3535108,3816170⟩,
  ⟨3535031,3816099⟩,
  ⟨3534953,3816027⟩,
  ⟨3534876,3815955⟩,
  ⟨3534799,3815883⟩,
  ⟨3534721,3815811⟩,
  ⟨3534644,3815739⟩,
  ⟨3534567,3815668⟩,
  ⟨3534489,3815596⟩,
  ⟨3534412,3815524⟩
]

theorem screenA125000Block06848_06880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06848 screenA125000Boundary06880 screenA125000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6848 screenA125000Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06880_06912 : List CellEndpoint := [
  ⟨3534335,3815452⟩,
  ⟨3534258,3815380⟩,
  ⟨3534180,3815309⟩,
  ⟨3534103,3815237⟩,
  ⟨3534026,3815165⟩,
  ⟨3533949,3815093⟩,
  ⟨3533871,3815022⟩,
  ⟨3533794,3814950⟩,
  ⟨3533717,3814878⟩,
  ⟨3533640,3814807⟩,
  ⟨3533563,3814735⟩,
  ⟨3533485,3814663⟩,
  ⟨3533408,3814591⟩,
  ⟨3533331,3814520⟩,
  ⟨3533254,3814448⟩,
  ⟨3533177,3814377⟩,
  ⟨3533100,3814305⟩,
  ⟨3533023,3814233⟩,
  ⟨3532945,3814162⟩,
  ⟨3532868,3814090⟩,
  ⟨3532791,3814018⟩,
  ⟨3532714,3813947⟩,
  ⟨3532637,3813875⟩,
  ⟨3532560,3813804⟩,
  ⟨3532483,3813732⟩,
  ⟨3532406,3813661⟩,
  ⟨3532329,3813589⟩,
  ⟨3532252,3813518⟩,
  ⟨3532175,3813446⟩,
  ⟨3532098,3813374⟩,
  ⟨3532021,3813303⟩,
  ⟨3531944,3813231⟩
]

theorem screenA125000Block06880_06912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06880 screenA125000Boundary06912 screenA125000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6880 screenA125000Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06912_06944 : List CellEndpoint := [
  ⟨3531867,3813160⟩,
  ⟨3531790,3813089⟩,
  ⟨3531713,3813017⟩,
  ⟨3531636,3812946⟩,
  ⟨3531559,3812874⟩,
  ⟨3531482,3812803⟩,
  ⟨3531405,3812731⟩,
  ⟨3531328,3812660⟩,
  ⟨3531251,3812588⟩,
  ⟨3531175,3812517⟩,
  ⟨3531098,3812446⟩,
  ⟨3531021,3812374⟩,
  ⟨3530944,3812303⟩,
  ⟨3530867,3812231⟩,
  ⟨3530790,3812160⟩,
  ⟨3530713,3812089⟩,
  ⟨3530637,3812017⟩,
  ⟨3530560,3811946⟩,
  ⟨3530483,3811875⟩,
  ⟨3530406,3811803⟩,
  ⟨3530329,3811732⟩,
  ⟨3530253,3811661⟩,
  ⟨3530176,3811590⟩,
  ⟨3530099,3811518⟩,
  ⟨3530022,3811447⟩,
  ⟨3529946,3811376⟩,
  ⟨3529869,3811305⟩,
  ⟨3529792,3811233⟩,
  ⟨3529715,3811162⟩,
  ⟨3529639,3811091⟩,
  ⟨3529562,3811020⟩,
  ⟨3529485,3810948⟩
]

theorem screenA125000Block06912_06944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06912 screenA125000Boundary06944 screenA125000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6912 screenA125000Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06944_06976 : List CellEndpoint := [
  ⟨3529409,3810877⟩,
  ⟨3529332,3810806⟩,
  ⟨3529255,3810735⟩,
  ⟨3529179,3810664⟩,
  ⟨3529102,3810592⟩,
  ⟨3529025,3810521⟩,
  ⟨3528949,3810450⟩,
  ⟨3528872,3810379⟩,
  ⟨3528795,3810308⟩,
  ⟨3528719,3810237⟩,
  ⟨3528642,3810166⟩,
  ⟨3528566,3810095⟩,
  ⟨3528489,3810024⟩,
  ⟨3528413,3809952⟩,
  ⟨3528336,3809881⟩,
  ⟨3528260,3809810⟩,
  ⟨3528183,3809739⟩,
  ⟨3528106,3809668⟩,
  ⟨3528030,3809597⟩,
  ⟨3527953,3809526⟩,
  ⟨3527877,3809455⟩,
  ⟨3527800,3809384⟩,
  ⟨3527724,3809313⟩,
  ⟨3527648,3809242⟩,
  ⟨3527571,3809171⟩,
  ⟨3527495,3809100⟩,
  ⟨3527418,3809029⟩,
  ⟨3527342,3808958⟩,
  ⟨3527265,3808887⟩,
  ⟨3527189,3808816⟩,
  ⟨3527113,3808745⟩,
  ⟨3527036,3808675⟩
]

theorem screenA125000Block06944_06976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06944 screenA125000Boundary06976 screenA125000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6944 screenA125000Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06976_07008 : List CellEndpoint := [
  ⟨3526960,3808604⟩,
  ⟨3526883,3808533⟩,
  ⟨3526807,3808462⟩,
  ⟨3526731,3808391⟩,
  ⟨3526654,3808320⟩,
  ⟨3526578,3808249⟩,
  ⟨3526502,3808178⟩,
  ⟨3526425,3808108⟩,
  ⟨3526349,3808037⟩,
  ⟨3526273,3807966⟩,
  ⟨3526196,3807895⟩,
  ⟨3526120,3807824⟩,
  ⟨3526044,3807753⟩,
  ⟨3525968,3807683⟩,
  ⟨3525891,3807612⟩,
  ⟨3525815,3807541⟩,
  ⟨3525739,3807470⟩,
  ⟨3525663,3807400⟩,
  ⟨3525586,3807329⟩,
  ⟨3525510,3807258⟩,
  ⟨3525434,3807187⟩,
  ⟨3525358,3807117⟩,
  ⟨3525282,3807046⟩,
  ⟨3525205,3806975⟩,
  ⟨3525129,3806905⟩,
  ⟨3525053,3806834⟩,
  ⟨3524977,3806763⟩,
  ⟨3524901,3806693⟩,
  ⟨3524825,3806622⟩,
  ⟨3524749,3806551⟩,
  ⟨3524673,3806481⟩,
  ⟨3524596,3806410⟩
]

theorem screenA125000Block06976_07008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06976 screenA125000Boundary07008 screenA125000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 6976 screenA125000Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07008_07040 : List CellEndpoint := [
  ⟨3524520,3806339⟩,
  ⟨3524444,3806269⟩,
  ⟨3524368,3806198⟩,
  ⟨3524292,3806128⟩,
  ⟨3524216,3806057⟩,
  ⟨3524140,3805986⟩,
  ⟨3524064,3805916⟩,
  ⟨3523988,3805845⟩,
  ⟨3523912,3805775⟩,
  ⟨3523836,3805704⟩,
  ⟨3523760,3805634⟩,
  ⟨3523684,3805563⟩,
  ⟨3523608,3805493⟩,
  ⟨3523532,3805422⟩,
  ⟨3523456,3805352⟩,
  ⟨3523380,3805281⟩,
  ⟨3523304,3805211⟩,
  ⟨3523228,3805140⟩,
  ⟨3523152,3805070⟩,
  ⟨3523076,3804999⟩,
  ⟨3523000,3804929⟩,
  ⟨3522925,3804858⟩,
  ⟨3522849,3804788⟩,
  ⟨3522773,3804717⟩,
  ⟨3522697,3804647⟩,
  ⟨3522621,3804577⟩,
  ⟨3522545,3804506⟩,
  ⟨3522469,3804436⟩,
  ⟨3522394,3804366⟩,
  ⟨3522318,3804295⟩,
  ⟨3522242,3804225⟩,
  ⟨3522166,3804154⟩
]

theorem screenA125000Block07008_07040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07008 screenA125000Boundary07040 screenA125000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7008 screenA125000Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07040_07072 : List CellEndpoint := [
  ⟨3522090,3804084⟩,
  ⟨3522014,3804014⟩,
  ⟨3521939,3803943⟩,
  ⟨3521863,3803873⟩,
  ⟨3521787,3803803⟩,
  ⟨3521711,3803733⟩,
  ⟨3521636,3803662⟩,
  ⟨3521560,3803592⟩,
  ⟨3521484,3803522⟩,
  ⟨3521408,3803451⟩,
  ⟨3521333,3803381⟩,
  ⟨3521257,3803311⟩,
  ⟨3521181,3803241⟩,
  ⟨3521106,3803171⟩,
  ⟨3521030,3803100⟩,
  ⟨3520954,3803030⟩,
  ⟨3520879,3802960⟩,
  ⟨3520803,3802890⟩,
  ⟨3520727,3802820⟩,
  ⟨3520652,3802749⟩,
  ⟨3520576,3802679⟩,
  ⟨3520500,3802609⟩,
  ⟨3520425,3802539⟩,
  ⟨3520349,3802469⟩,
  ⟨3520274,3802399⟩,
  ⟨3520198,3802329⟩,
  ⟨3520122,3802258⟩,
  ⟨3520047,3802188⟩,
  ⟨3519971,3802118⟩,
  ⟨3519896,3802048⟩,
  ⟨3519820,3801978⟩,
  ⟨3519745,3801908⟩
]

theorem screenA125000Block07040_07072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07040 screenA125000Boundary07072 screenA125000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7040 screenA125000Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07072_07104 : List CellEndpoint := [
  ⟨3519669,3801838⟩,
  ⟨3519594,3801768⟩,
  ⟨3519518,3801698⟩,
  ⟨3519443,3801628⟩,
  ⟨3519367,3801558⟩,
  ⟨3519292,3801488⟩,
  ⟨3519216,3801418⟩,
  ⟨3519141,3801348⟩,
  ⟨3519065,3801278⟩,
  ⟨3518990,3801208⟩,
  ⟨3518915,3801138⟩,
  ⟨3518839,3801068⟩,
  ⟨3518764,3800998⟩,
  ⟨3518688,3800928⟩,
  ⟨3518613,3800858⟩,
  ⟨3518538,3800788⟩,
  ⟨3518462,3800718⟩,
  ⟨3518387,3800648⟩,
  ⟨3518312,3800578⟩,
  ⟨3518236,3800509⟩,
  ⟨3518161,3800439⟩,
  ⟨3518086,3800369⟩,
  ⟨3518010,3800299⟩,
  ⟨3517935,3800229⟩,
  ⟨3517860,3800159⟩,
  ⟨3517784,3800089⟩,
  ⟨3517709,3800020⟩,
  ⟨3517634,3799950⟩,
  ⟨3517558,3799880⟩,
  ⟨3517483,3799810⟩,
  ⟨3517408,3799740⟩,
  ⟨3517333,3799671⟩
]

theorem screenA125000Block07072_07104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07072 screenA125000Boundary07104 screenA125000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7072 screenA125000Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07104_07136 : List CellEndpoint := [
  ⟨3517257,3799601⟩,
  ⟨3517182,3799531⟩,
  ⟨3517107,3799461⟩,
  ⟨3517032,3799391⟩,
  ⟨3516957,3799322⟩,
  ⟨3516881,3799252⟩,
  ⟨3516806,3799182⟩,
  ⟨3516731,3799113⟩,
  ⟨3516656,3799043⟩,
  ⟨3516581,3798973⟩,
  ⟨3516506,3798903⟩,
  ⟨3516431,3798834⟩,
  ⟨3516355,3798764⟩,
  ⟨3516280,3798694⟩,
  ⟨3516205,3798625⟩,
  ⟨3516130,3798555⟩,
  ⟨3516055,3798485⟩,
  ⟨3515980,3798416⟩,
  ⟨3515905,3798346⟩,
  ⟨3515830,3798277⟩,
  ⟨3515755,3798207⟩,
  ⟨3515680,3798137⟩,
  ⟨3515605,3798068⟩,
  ⟨3515530,3797998⟩,
  ⟨3515455,3797929⟩,
  ⟨3515380,3797859⟩,
  ⟨3515305,3797790⟩,
  ⟨3515230,3797720⟩,
  ⟨3515155,3797650⟩,
  ⟨3515080,3797581⟩,
  ⟨3515005,3797511⟩,
  ⟨3514930,3797442⟩
]

theorem screenA125000Block07104_07136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07104 screenA125000Boundary07136 screenA125000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7104 screenA125000Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07136_07168 : List CellEndpoint := [
  ⟨3514855,3797372⟩,
  ⟨3514780,3797303⟩,
  ⟨3514705,3797233⟩,
  ⟨3514630,3797164⟩,
  ⟨3514555,3797094⟩,
  ⟨3514480,3797025⟩,
  ⟨3514405,3796956⟩,
  ⟨3514330,3796886⟩,
  ⟨3514256,3796817⟩,
  ⟨3514181,3796747⟩,
  ⟨3514106,3796678⟩,
  ⟨3514031,3796608⟩,
  ⟨3513956,3796539⟩,
  ⟨3513881,3796470⟩,
  ⟨3513806,3796400⟩,
  ⟨3513732,3796331⟩,
  ⟨3513657,3796262⟩,
  ⟨3513582,3796192⟩,
  ⟨3513507,3796123⟩,
  ⟨3513432,3796054⟩,
  ⟨3513358,3795984⟩,
  ⟨3513283,3795915⟩,
  ⟨3513208,3795846⟩,
  ⟨3513133,3795776⟩,
  ⟨3513059,3795707⟩,
  ⟨3512984,3795638⟩,
  ⟨3512909,3795568⟩,
  ⟨3512834,3795499⟩,
  ⟨3512760,3795430⟩,
  ⟨3512685,3795361⟩,
  ⟨3512610,3795291⟩,
  ⟨3512536,3795222⟩
]

theorem screenA125000Block07136_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07136 screenA125000Boundary07168 screenA125000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7136 screenA125000Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows06656_06720 : List CellEndpoint := screenA125000Rows06656_06688++screenA125000Rows06688_06720
theorem screenA125000Block06656_06720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06656 screenA125000Boundary06720 screenA125000Rows06656_06720 :=
  screenA125000Block06656_06688.append screenA125000Block06688_06720

def screenA125000Rows06720_06784 : List CellEndpoint := screenA125000Rows06720_06752++screenA125000Rows06752_06784
theorem screenA125000Block06720_06784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06720 screenA125000Boundary06784 screenA125000Rows06720_06784 :=
  screenA125000Block06720_06752.append screenA125000Block06752_06784

def screenA125000Rows06656_06784 : List CellEndpoint := screenA125000Rows06656_06720++screenA125000Rows06720_06784
theorem screenA125000Block06656_06784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06656 screenA125000Boundary06784 screenA125000Rows06656_06784 :=
  screenA125000Block06656_06720.append screenA125000Block06720_06784

def screenA125000Rows06784_06848 : List CellEndpoint := screenA125000Rows06784_06816++screenA125000Rows06816_06848
theorem screenA125000Block06784_06848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06784 screenA125000Boundary06848 screenA125000Rows06784_06848 :=
  screenA125000Block06784_06816.append screenA125000Block06816_06848

def screenA125000Rows06848_06912 : List CellEndpoint := screenA125000Rows06848_06880++screenA125000Rows06880_06912
theorem screenA125000Block06848_06912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06848 screenA125000Boundary06912 screenA125000Rows06848_06912 :=
  screenA125000Block06848_06880.append screenA125000Block06880_06912

def screenA125000Rows06784_06912 : List CellEndpoint := screenA125000Rows06784_06848++screenA125000Rows06848_06912
theorem screenA125000Block06784_06912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06784 screenA125000Boundary06912 screenA125000Rows06784_06912 :=
  screenA125000Block06784_06848.append screenA125000Block06848_06912

def screenA125000Rows06656_06912 : List CellEndpoint := screenA125000Rows06656_06784++screenA125000Rows06784_06912
theorem screenA125000Block06656_06912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06656 screenA125000Boundary06912 screenA125000Rows06656_06912 :=
  screenA125000Block06656_06784.append screenA125000Block06784_06912

def screenA125000Rows06912_06976 : List CellEndpoint := screenA125000Rows06912_06944++screenA125000Rows06944_06976
theorem screenA125000Block06912_06976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06912 screenA125000Boundary06976 screenA125000Rows06912_06976 :=
  screenA125000Block06912_06944.append screenA125000Block06944_06976

def screenA125000Rows06976_07040 : List CellEndpoint := screenA125000Rows06976_07008++screenA125000Rows07008_07040
theorem screenA125000Block06976_07040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06976 screenA125000Boundary07040 screenA125000Rows06976_07040 :=
  screenA125000Block06976_07008.append screenA125000Block07008_07040

def screenA125000Rows06912_07040 : List CellEndpoint := screenA125000Rows06912_06976++screenA125000Rows06976_07040
theorem screenA125000Block06912_07040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06912 screenA125000Boundary07040 screenA125000Rows06912_07040 :=
  screenA125000Block06912_06976.append screenA125000Block06976_07040

def screenA125000Rows07040_07104 : List CellEndpoint := screenA125000Rows07040_07072++screenA125000Rows07072_07104
theorem screenA125000Block07040_07104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07040 screenA125000Boundary07104 screenA125000Rows07040_07104 :=
  screenA125000Block07040_07072.append screenA125000Block07072_07104

def screenA125000Rows07104_07168 : List CellEndpoint := screenA125000Rows07104_07136++screenA125000Rows07136_07168
theorem screenA125000Block07104_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07104 screenA125000Boundary07168 screenA125000Rows07104_07168 :=
  screenA125000Block07104_07136.append screenA125000Block07136_07168

def screenA125000Rows07040_07168 : List CellEndpoint := screenA125000Rows07040_07104++screenA125000Rows07104_07168
theorem screenA125000Block07040_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07040 screenA125000Boundary07168 screenA125000Rows07040_07168 :=
  screenA125000Block07040_07104.append screenA125000Block07104_07168

def screenA125000Rows06912_07168 : List CellEndpoint := screenA125000Rows06912_07040++screenA125000Rows07040_07168
theorem screenA125000Block06912_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06912 screenA125000Boundary07168 screenA125000Rows06912_07168 :=
  screenA125000Block06912_07040.append screenA125000Block07040_07168

def screenA125000Rows06656_07168 : List CellEndpoint := screenA125000Rows06656_06912++screenA125000Rows06912_07168
theorem screenA125000Block06656_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06656 screenA125000Boundary07168 screenA125000Rows06656_07168 :=
  screenA125000Block06656_06912.append screenA125000Block06912_07168

end V8.RealModel.ScreenGrid

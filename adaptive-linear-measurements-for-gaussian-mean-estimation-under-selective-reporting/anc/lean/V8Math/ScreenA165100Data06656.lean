import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows06656_06688 : List CellEndpoint := [
  ⟨3628368,3903236⟩,
  ⟨3628290,3903164⟩,
  ⟨3628212,3903091⟩,
  ⟨3628134,3903018⟩,
  ⟨3628056,3902946⟩,
  ⟨3627978,3902873⟩,
  ⟨3627901,3902800⟩,
  ⟨3627823,3902728⟩,
  ⟨3627745,3902655⟩,
  ⟨3627667,3902583⟩,
  ⟨3627589,3902510⟩,
  ⟨3627512,3902437⟩,
  ⟨3627434,3902365⟩,
  ⟨3627356,3902292⟩,
  ⟨3627278,3902220⟩,
  ⟨3627201,3902147⟩,
  ⟨3627123,3902075⟩,
  ⟨3627045,3902002⟩,
  ⟨3626967,3901929⟩,
  ⟨3626890,3901857⟩,
  ⟨3626812,3901784⟩,
  ⟨3626734,3901712⟩,
  ⟨3626657,3901639⟩,
  ⟨3626579,3901567⟩,
  ⟨3626501,3901495⟩,
  ⟨3626424,3901422⟩,
  ⟨3626346,3901350⟩,
  ⟨3626269,3901277⟩,
  ⟨3626191,3901205⟩,
  ⟨3626113,3901132⟩,
  ⟨3626036,3901060⟩,
  ⟨3625958,3900988⟩
]

theorem screenA165100Block06656_06688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06656 screenA165100Boundary06688 screenA165100Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6656 screenA165100Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06688_06720 : List CellEndpoint := [
  ⟨3625881,3900915⟩,
  ⟨3625803,3900843⟩,
  ⟨3625725,3900770⟩,
  ⟨3625648,3900698⟩,
  ⟨3625570,3900626⟩,
  ⟨3625493,3900553⟩,
  ⟨3625415,3900481⟩,
  ⟨3625338,3900409⟩,
  ⟨3625260,3900336⟩,
  ⟨3625183,3900264⟩,
  ⟨3625105,3900192⟩,
  ⟨3625028,3900119⟩,
  ⟨3624950,3900047⟩,
  ⟨3624873,3899975⟩,
  ⟨3624796,3899903⟩,
  ⟨3624718,3899830⟩,
  ⟨3624641,3899758⟩,
  ⟨3624563,3899686⟩,
  ⟨3624486,3899614⟩,
  ⟨3624409,3899542⟩,
  ⟨3624331,3899469⟩,
  ⟨3624254,3899397⟩,
  ⟨3624176,3899325⟩,
  ⟨3624099,3899253⟩,
  ⟨3624022,3899181⟩,
  ⟨3623944,3899108⟩,
  ⟨3623867,3899036⟩,
  ⟨3623790,3898964⟩,
  ⟨3623713,3898892⟩,
  ⟨3623635,3898820⟩,
  ⟨3623558,3898748⟩,
  ⟨3623481,3898676⟩
]

theorem screenA165100Block06688_06720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06688 screenA165100Boundary06720 screenA165100Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6688 screenA165100Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06720_06752 : List CellEndpoint := [
  ⟨3623403,3898604⟩,
  ⟨3623326,3898532⟩,
  ⟨3623249,3898460⟩,
  ⟨3623172,3898387⟩,
  ⟨3623095,3898315⟩,
  ⟨3623017,3898243⟩,
  ⟨3622940,3898171⟩,
  ⟨3622863,3898099⟩,
  ⟨3622786,3898027⟩,
  ⟨3622709,3897955⟩,
  ⟨3622631,3897883⟩,
  ⟨3622554,3897811⟩,
  ⟨3622477,3897739⟩,
  ⟨3622400,3897667⟩,
  ⟨3622323,3897596⟩,
  ⟨3622246,3897524⟩,
  ⟨3622169,3897452⟩,
  ⟨3622092,3897380⟩,
  ⟨3622015,3897308⟩,
  ⟨3621938,3897236⟩,
  ⟨3621861,3897164⟩,
  ⟨3621783,3897092⟩,
  ⟨3621706,3897020⟩,
  ⟨3621629,3896948⟩,
  ⟨3621552,3896877⟩,
  ⟨3621475,3896805⟩,
  ⟨3621398,3896733⟩,
  ⟨3621321,3896661⟩,
  ⟨3621244,3896589⟩,
  ⟨3621167,3896517⟩,
  ⟨3621091,3896446⟩,
  ⟨3621014,3896374⟩
]

theorem screenA165100Block06720_06752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06720 screenA165100Boundary06752 screenA165100Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6720 screenA165100Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06752_06784 : List CellEndpoint := [
  ⟨3620937,3896302⟩,
  ⟨3620860,3896230⟩,
  ⟨3620783,3896158⟩,
  ⟨3620706,3896087⟩,
  ⟨3620629,3896015⟩,
  ⟨3620552,3895943⟩,
  ⟨3620475,3895872⟩,
  ⟨3620398,3895800⟩,
  ⟨3620321,3895728⟩,
  ⟨3620245,3895656⟩,
  ⟨3620168,3895585⟩,
  ⟨3620091,3895513⟩,
  ⟨3620014,3895441⟩,
  ⟨3619937,3895370⟩,
  ⟨3619860,3895298⟩,
  ⟨3619784,3895226⟩,
  ⟨3619707,3895155⟩,
  ⟨3619630,3895083⟩,
  ⟨3619553,3895012⟩,
  ⟨3619477,3894940⟩,
  ⟨3619400,3894868⟩,
  ⟨3619323,3894797⟩,
  ⟨3619246,3894725⟩,
  ⟨3619170,3894654⟩,
  ⟨3619093,3894582⟩,
  ⟨3619016,3894511⟩,
  ⟨3618940,3894439⟩,
  ⟨3618863,3894367⟩,
  ⟨3618786,3894296⟩,
  ⟨3618710,3894224⟩,
  ⟨3618633,3894153⟩,
  ⟨3618556,3894081⟩
]

theorem screenA165100Block06752_06784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06752 screenA165100Boundary06784 screenA165100Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6752 screenA165100Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06784_06816 : List CellEndpoint := [
  ⟨3618480,3894010⟩,
  ⟨3618403,3893939⟩,
  ⟨3618326,3893867⟩,
  ⟨3618250,3893796⟩,
  ⟨3618173,3893724⟩,
  ⟨3618097,3893653⟩,
  ⟨3618020,3893581⟩,
  ⟨3617943,3893510⟩,
  ⟨3617867,3893438⟩,
  ⟨3617790,3893367⟩,
  ⟨3617714,3893296⟩,
  ⟨3617637,3893224⟩,
  ⟨3617561,3893153⟩,
  ⟨3617484,3893082⟩,
  ⟨3617408,3893010⟩,
  ⟨3617331,3892939⟩,
  ⟨3617255,3892868⟩,
  ⟨3617178,3892796⟩,
  ⟨3617102,3892725⟩,
  ⟨3617025,3892654⟩,
  ⟨3616949,3892582⟩,
  ⟨3616873,3892511⟩,
  ⟨3616796,3892440⟩,
  ⟨3616720,3892369⟩,
  ⟨3616643,3892297⟩,
  ⟨3616567,3892226⟩,
  ⟨3616490,3892155⟩,
  ⟨3616414,3892084⟩,
  ⟨3616338,3892012⟩,
  ⟨3616261,3891941⟩,
  ⟨3616185,3891870⟩,
  ⟨3616109,3891799⟩
]

theorem screenA165100Block06784_06816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06784 screenA165100Boundary06816 screenA165100Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6784 screenA165100Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06816_06848 : List CellEndpoint := [
  ⟨3616032,3891728⟩,
  ⟨3615956,3891656⟩,
  ⟨3615880,3891585⟩,
  ⟨3615803,3891514⟩,
  ⟨3615727,3891443⟩,
  ⟨3615651,3891372⟩,
  ⟨3615575,3891301⟩,
  ⟨3615498,3891230⟩,
  ⟨3615422,3891158⟩,
  ⟨3615346,3891087⟩,
  ⟨3615270,3891016⟩,
  ⟨3615193,3890945⟩,
  ⟨3615117,3890874⟩,
  ⟨3615041,3890803⟩,
  ⟨3614965,3890732⟩,
  ⟨3614889,3890661⟩,
  ⟨3614812,3890590⟩,
  ⟨3614736,3890519⟩,
  ⟨3614660,3890448⟩,
  ⟨3614584,3890377⟩,
  ⟨3614508,3890306⟩,
  ⟨3614432,3890235⟩,
  ⟨3614356,3890164⟩,
  ⟨3614279,3890093⟩,
  ⟨3614203,3890022⟩,
  ⟨3614127,3889951⟩,
  ⟨3614051,3889880⟩,
  ⟨3613975,3889809⟩,
  ⟨3613899,3889738⟩,
  ⟨3613823,3889667⟩,
  ⟨3613747,3889596⟩,
  ⟨3613671,3889526⟩
]

theorem screenA165100Block06816_06848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06816 screenA165100Boundary06848 screenA165100Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6816 screenA165100Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06848_06880 : List CellEndpoint := [
  ⟨3613595,3889455⟩,
  ⟨3613519,3889384⟩,
  ⟨3613443,3889313⟩,
  ⟨3613367,3889242⟩,
  ⟨3613291,3889171⟩,
  ⟨3613215,3889100⟩,
  ⟨3613139,3889030⟩,
  ⟨3613063,3888959⟩,
  ⟨3612987,3888888⟩,
  ⟨3612911,3888817⟩,
  ⟨3612835,3888746⟩,
  ⟨3612759,3888675⟩,
  ⟨3612683,3888605⟩,
  ⟨3612608,3888534⟩,
  ⟨3612532,3888463⟩,
  ⟨3612456,3888392⟩,
  ⟨3612380,3888322⟩,
  ⟨3612304,3888251⟩,
  ⟨3612228,3888180⟩,
  ⟨3612152,3888110⟩,
  ⟨3612077,3888039⟩,
  ⟨3612001,3887968⟩,
  ⟨3611925,3887897⟩,
  ⟨3611849,3887827⟩,
  ⟨3611773,3887756⟩,
  ⟨3611697,3887685⟩,
  ⟨3611622,3887615⟩,
  ⟨3611546,3887544⟩,
  ⟨3611470,3887474⟩,
  ⟨3611394,3887403⟩,
  ⟨3611319,3887332⟩,
  ⟨3611243,3887262⟩
]

theorem screenA165100Block06848_06880 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06848 screenA165100Boundary06880 screenA165100Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6848 screenA165100Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06880_06912 : List CellEndpoint := [
  ⟨3611167,3887191⟩,
  ⟨3611092,3887121⟩,
  ⟨3611016,3887050⟩,
  ⟨3610940,3886979⟩,
  ⟨3610864,3886909⟩,
  ⟨3610789,3886838⟩,
  ⟨3610713,3886768⟩,
  ⟨3610637,3886697⟩,
  ⟨3610562,3886627⟩,
  ⟨3610486,3886556⟩,
  ⟨3610411,3886486⟩,
  ⟨3610335,3886415⟩,
  ⟨3610259,3886345⟩,
  ⟨3610184,3886274⟩,
  ⟨3610108,3886204⟩,
  ⟨3610033,3886133⟩,
  ⟨3609957,3886063⟩,
  ⟨3609881,3885992⟩,
  ⟨3609806,3885922⟩,
  ⟨3609730,3885852⟩,
  ⟨3609655,3885781⟩,
  ⟨3609579,3885711⟩,
  ⟨3609504,3885640⟩,
  ⟨3609428,3885570⟩,
  ⟨3609353,3885500⟩,
  ⟨3609277,3885429⟩,
  ⟨3609202,3885359⟩,
  ⟨3609126,3885289⟩,
  ⟨3609051,3885218⟩,
  ⟨3608975,3885148⟩,
  ⟨3608900,3885078⟩,
  ⟨3608824,3885007⟩
]

theorem screenA165100Block06880_06912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06880 screenA165100Boundary06912 screenA165100Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6880 screenA165100Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06912_06944 : List CellEndpoint := [
  ⟨3608749,3884937⟩,
  ⟨3608674,3884867⟩,
  ⟨3608598,3884796⟩,
  ⟨3608523,3884726⟩,
  ⟨3608447,3884656⟩,
  ⟨3608372,3884586⟩,
  ⟨3608297,3884515⟩,
  ⟨3608221,3884445⟩,
  ⟨3608146,3884375⟩,
  ⟨3608071,3884305⟩,
  ⟨3607995,3884234⟩,
  ⟨3607920,3884164⟩,
  ⟨3607845,3884094⟩,
  ⟨3607769,3884024⟩,
  ⟨3607694,3883954⟩,
  ⟨3607619,3883883⟩,
  ⟨3607543,3883813⟩,
  ⟨3607468,3883743⟩,
  ⟨3607393,3883673⟩,
  ⟨3607318,3883603⟩,
  ⟨3607242,3883533⟩,
  ⟨3607167,3883463⟩,
  ⟨3607092,3883393⟩,
  ⟨3607017,3883322⟩,
  ⟨3606942,3883252⟩,
  ⟨3606866,3883182⟩,
  ⟨3606791,3883112⟩,
  ⟨3606716,3883042⟩,
  ⟨3606641,3882972⟩,
  ⟨3606566,3882902⟩,
  ⟨3606491,3882832⟩,
  ⟨3606415,3882762⟩
]

theorem screenA165100Block06912_06944 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06912 screenA165100Boundary06944 screenA165100Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6912 screenA165100Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06944_06976 : List CellEndpoint := [
  ⟨3606340,3882692⟩,
  ⟨3606265,3882622⟩,
  ⟨3606190,3882552⟩,
  ⟨3606115,3882482⟩,
  ⟨3606040,3882412⟩,
  ⟨3605965,3882342⟩,
  ⟨3605890,3882272⟩,
  ⟨3605815,3882202⟩,
  ⟨3605740,3882132⟩,
  ⟨3605665,3882062⟩,
  ⟨3605590,3881992⟩,
  ⟨3605515,3881922⟩,
  ⟨3605439,3881852⟩,
  ⟨3605364,3881783⟩,
  ⟨3605289,3881713⟩,
  ⟨3605214,3881643⟩,
  ⟨3605140,3881573⟩,
  ⟨3605065,3881503⟩,
  ⟨3604990,3881433⟩,
  ⟨3604915,3881363⟩,
  ⟨3604840,3881294⟩,
  ⟨3604765,3881224⟩,
  ⟨3604690,3881154⟩,
  ⟨3604615,3881084⟩,
  ⟨3604540,3881014⟩,
  ⟨3604465,3880944⟩,
  ⟨3604390,3880875⟩,
  ⟨3604315,3880805⟩,
  ⟨3604240,3880735⟩,
  ⟨3604166,3880665⟩,
  ⟨3604091,3880596⟩,
  ⟨3604016,3880526⟩
]

theorem screenA165100Block06944_06976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06944 screenA165100Boundary06976 screenA165100Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6944 screenA165100Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06976_07008 : List CellEndpoint := [
  ⟨3603941,3880456⟩,
  ⟨3603866,3880386⟩,
  ⟨3603791,3880317⟩,
  ⟨3603717,3880247⟩,
  ⟨3603642,3880177⟩,
  ⟨3603567,3880108⟩,
  ⟨3603492,3880038⟩,
  ⟨3603417,3879968⟩,
  ⟨3603343,3879899⟩,
  ⟨3603268,3879829⟩,
  ⟨3603193,3879759⟩,
  ⟨3603118,3879690⟩,
  ⟨3603044,3879620⟩,
  ⟨3602969,3879550⟩,
  ⟨3602894,3879481⟩,
  ⟨3602820,3879411⟩,
  ⟨3602745,3879342⟩,
  ⟨3602670,3879272⟩,
  ⟨3602596,3879203⟩,
  ⟨3602521,3879133⟩,
  ⟨3602446,3879063⟩,
  ⟨3602372,3878994⟩,
  ⟨3602297,3878924⟩,
  ⟨3602222,3878855⟩,
  ⟨3602148,3878785⟩,
  ⟨3602073,3878716⟩,
  ⟨3601998,3878646⟩,
  ⟨3601924,3878577⟩,
  ⟨3601849,3878507⟩,
  ⟨3601775,3878438⟩,
  ⟨3601700,3878368⟩,
  ⟨3601626,3878299⟩
]

theorem screenA165100Block06976_07008 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06976 screenA165100Boundary07008 screenA165100Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 6976 screenA165100Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07008_07040 : List CellEndpoint := [
  ⟨3601551,3878229⟩,
  ⟨3601477,3878160⟩,
  ⟨3601402,3878091⟩,
  ⟨3601327,3878021⟩,
  ⟨3601253,3877952⟩,
  ⟨3601178,3877882⟩,
  ⟨3601104,3877813⟩,
  ⟨3601030,3877744⟩,
  ⟨3600955,3877674⟩,
  ⟨3600881,3877605⟩,
  ⟨3600806,3877535⟩,
  ⟨3600732,3877466⟩,
  ⟨3600657,3877397⟩,
  ⟨3600583,3877327⟩,
  ⟨3600508,3877258⟩,
  ⟨3600434,3877189⟩,
  ⟨3600360,3877120⟩,
  ⟨3600285,3877050⟩,
  ⟨3600211,3876981⟩,
  ⟨3600136,3876912⟩,
  ⟨3600062,3876842⟩,
  ⟨3599988,3876773⟩,
  ⟨3599913,3876704⟩,
  ⟨3599839,3876635⟩,
  ⟨3599765,3876565⟩,
  ⟨3599690,3876496⟩,
  ⟨3599616,3876427⟩,
  ⟨3599542,3876358⟩,
  ⟨3599467,3876289⟩,
  ⟨3599393,3876219⟩,
  ⟨3599319,3876150⟩,
  ⟨3599245,3876081⟩
]

theorem screenA165100Block07008_07040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07008 screenA165100Boundary07040 screenA165100Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7008 screenA165100Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07040_07072 : List CellEndpoint := [
  ⟨3599170,3876012⟩,
  ⟨3599096,3875943⟩,
  ⟨3599022,3875873⟩,
  ⟨3598948,3875804⟩,
  ⟨3598873,3875735⟩,
  ⟨3598799,3875666⟩,
  ⟨3598725,3875597⟩,
  ⟨3598651,3875528⟩,
  ⟨3598577,3875459⟩,
  ⟨3598502,3875390⟩,
  ⟨3598428,3875321⟩,
  ⟨3598354,3875252⟩,
  ⟨3598280,3875182⟩,
  ⟨3598206,3875113⟩,
  ⟨3598132,3875044⟩,
  ⟨3598057,3874975⟩,
  ⟨3597983,3874906⟩,
  ⟨3597909,3874837⟩,
  ⟨3597835,3874768⟩,
  ⟨3597761,3874699⟩,
  ⟨3597687,3874630⟩,
  ⟨3597613,3874561⟩,
  ⟨3597539,3874492⟩,
  ⟨3597465,3874423⟩,
  ⟨3597391,3874354⟩,
  ⟨3597317,3874285⟩,
  ⟨3597243,3874216⟩,
  ⟨3597169,3874148⟩,
  ⟨3597095,3874079⟩,
  ⟨3597021,3874010⟩,
  ⟨3596947,3873941⟩,
  ⟨3596873,3873872⟩
]

theorem screenA165100Block07040_07072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07040 screenA165100Boundary07072 screenA165100Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7040 screenA165100Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07072_07104 : List CellEndpoint := [
  ⟨3596799,3873803⟩,
  ⟨3596725,3873734⟩,
  ⟨3596651,3873665⟩,
  ⟨3596577,3873596⟩,
  ⟨3596503,3873528⟩,
  ⟨3596429,3873459⟩,
  ⟨3596355,3873390⟩,
  ⟨3596281,3873321⟩,
  ⟨3596207,3873252⟩,
  ⟨3596133,3873183⟩,
  ⟨3596059,3873115⟩,
  ⟨3595985,3873046⟩,
  ⟨3595912,3872977⟩,
  ⟨3595838,3872908⟩,
  ⟨3595764,3872839⟩,
  ⟨3595690,3872771⟩,
  ⟨3595616,3872702⟩,
  ⟨3595542,3872633⟩,
  ⟨3595469,3872564⟩,
  ⟨3595395,3872496⟩,
  ⟨3595321,3872427⟩,
  ⟨3595247,3872358⟩,
  ⟨3595173,3872290⟩,
  ⟨3595100,3872221⟩,
  ⟨3595026,3872152⟩,
  ⟨3594952,3872084⟩,
  ⟨3594878,3872015⟩,
  ⟨3594805,3871946⟩,
  ⟨3594731,3871878⟩,
  ⟨3594657,3871809⟩,
  ⟨3594584,3871740⟩,
  ⟨3594510,3871672⟩
]

theorem screenA165100Block07072_07104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07072 screenA165100Boundary07104 screenA165100Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7072 screenA165100Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07104_07136 : List CellEndpoint := [
  ⟨3594436,3871603⟩,
  ⟨3594362,3871534⟩,
  ⟨3594289,3871466⟩,
  ⟨3594215,3871397⟩,
  ⟨3594141,3871329⟩,
  ⟨3594068,3871260⟩,
  ⟨3593994,3871192⟩,
  ⟨3593921,3871123⟩,
  ⟨3593847,3871054⟩,
  ⟨3593773,3870986⟩,
  ⟨3593700,3870917⟩,
  ⟨3593626,3870849⟩,
  ⟨3593553,3870780⟩,
  ⟨3593479,3870712⟩,
  ⟨3593405,3870643⟩,
  ⟨3593332,3870575⟩,
  ⟨3593258,3870506⟩,
  ⟨3593185,3870438⟩,
  ⟨3593111,3870369⟩,
  ⟨3593038,3870301⟩,
  ⟨3592964,3870233⟩,
  ⟨3592891,3870164⟩,
  ⟨3592817,3870096⟩,
  ⟨3592744,3870027⟩,
  ⟨3592670,3869959⟩,
  ⟨3592597,3869891⟩,
  ⟨3592523,3869822⟩,
  ⟨3592450,3869754⟩,
  ⟨3592376,3869685⟩,
  ⟨3592303,3869617⟩,
  ⟨3592229,3869549⟩,
  ⟨3592156,3869480⟩
]

theorem screenA165100Block07104_07136 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07104 screenA165100Boundary07136 screenA165100Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7104 screenA165100Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows07136_07168 : List CellEndpoint := [
  ⟨3592083,3869412⟩,
  ⟨3592009,3869344⟩,
  ⟨3591936,3869275⟩,
  ⟨3591862,3869207⟩,
  ⟨3591789,3869139⟩,
  ⟨3591716,3869070⟩,
  ⟨3591642,3869002⟩,
  ⟨3591569,3868934⟩,
  ⟨3591496,3868866⟩,
  ⟨3591422,3868797⟩,
  ⟨3591349,3868729⟩,
  ⟨3591276,3868661⟩,
  ⟨3591202,3868592⟩,
  ⟨3591129,3868524⟩,
  ⟨3591056,3868456⟩,
  ⟨3590982,3868388⟩,
  ⟨3590909,3868320⟩,
  ⟨3590836,3868251⟩,
  ⟨3590763,3868183⟩,
  ⟨3590689,3868115⟩,
  ⟨3590616,3868047⟩,
  ⟨3590543,3867979⟩,
  ⟨3590470,3867911⟩,
  ⟨3590396,3867842⟩,
  ⟨3590323,3867774⟩,
  ⟨3590250,3867706⟩,
  ⟨3590177,3867638⟩,
  ⟨3590104,3867570⟩,
  ⟨3590030,3867502⟩,
  ⟨3589957,3867434⟩,
  ⟨3589884,3867366⟩,
  ⟨3589811,3867298⟩
]

theorem screenA165100Block07136_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07136 screenA165100Boundary07168 screenA165100Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 7136 screenA165100Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows06656_06720 : List CellEndpoint := screenA165100Rows06656_06688++screenA165100Rows06688_06720
theorem screenA165100Block06656_06720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06656 screenA165100Boundary06720 screenA165100Rows06656_06720 :=
  screenA165100Block06656_06688.append screenA165100Block06688_06720

def screenA165100Rows06720_06784 : List CellEndpoint := screenA165100Rows06720_06752++screenA165100Rows06752_06784
theorem screenA165100Block06720_06784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06720 screenA165100Boundary06784 screenA165100Rows06720_06784 :=
  screenA165100Block06720_06752.append screenA165100Block06752_06784

def screenA165100Rows06656_06784 : List CellEndpoint := screenA165100Rows06656_06720++screenA165100Rows06720_06784
theorem screenA165100Block06656_06784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06656 screenA165100Boundary06784 screenA165100Rows06656_06784 :=
  screenA165100Block06656_06720.append screenA165100Block06720_06784

def screenA165100Rows06784_06848 : List CellEndpoint := screenA165100Rows06784_06816++screenA165100Rows06816_06848
theorem screenA165100Block06784_06848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06784 screenA165100Boundary06848 screenA165100Rows06784_06848 :=
  screenA165100Block06784_06816.append screenA165100Block06816_06848

def screenA165100Rows06848_06912 : List CellEndpoint := screenA165100Rows06848_06880++screenA165100Rows06880_06912
theorem screenA165100Block06848_06912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06848 screenA165100Boundary06912 screenA165100Rows06848_06912 :=
  screenA165100Block06848_06880.append screenA165100Block06880_06912

def screenA165100Rows06784_06912 : List CellEndpoint := screenA165100Rows06784_06848++screenA165100Rows06848_06912
theorem screenA165100Block06784_06912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06784 screenA165100Boundary06912 screenA165100Rows06784_06912 :=
  screenA165100Block06784_06848.append screenA165100Block06848_06912

def screenA165100Rows06656_06912 : List CellEndpoint := screenA165100Rows06656_06784++screenA165100Rows06784_06912
theorem screenA165100Block06656_06912 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06656 screenA165100Boundary06912 screenA165100Rows06656_06912 :=
  screenA165100Block06656_06784.append screenA165100Block06784_06912

def screenA165100Rows06912_06976 : List CellEndpoint := screenA165100Rows06912_06944++screenA165100Rows06944_06976
theorem screenA165100Block06912_06976 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06912 screenA165100Boundary06976 screenA165100Rows06912_06976 :=
  screenA165100Block06912_06944.append screenA165100Block06944_06976

def screenA165100Rows06976_07040 : List CellEndpoint := screenA165100Rows06976_07008++screenA165100Rows07008_07040
theorem screenA165100Block06976_07040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06976 screenA165100Boundary07040 screenA165100Rows06976_07040 :=
  screenA165100Block06976_07008.append screenA165100Block07008_07040

def screenA165100Rows06912_07040 : List CellEndpoint := screenA165100Rows06912_06976++screenA165100Rows06976_07040
theorem screenA165100Block06912_07040 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06912 screenA165100Boundary07040 screenA165100Rows06912_07040 :=
  screenA165100Block06912_06976.append screenA165100Block06976_07040

def screenA165100Rows07040_07104 : List CellEndpoint := screenA165100Rows07040_07072++screenA165100Rows07072_07104
theorem screenA165100Block07040_07104 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07040 screenA165100Boundary07104 screenA165100Rows07040_07104 :=
  screenA165100Block07040_07072.append screenA165100Block07072_07104

def screenA165100Rows07104_07168 : List CellEndpoint := screenA165100Rows07104_07136++screenA165100Rows07136_07168
theorem screenA165100Block07104_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07104 screenA165100Boundary07168 screenA165100Rows07104_07168 :=
  screenA165100Block07104_07136.append screenA165100Block07136_07168

def screenA165100Rows07040_07168 : List CellEndpoint := screenA165100Rows07040_07104++screenA165100Rows07104_07168
theorem screenA165100Block07040_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07040 screenA165100Boundary07168 screenA165100Rows07040_07168 :=
  screenA165100Block07040_07104.append screenA165100Block07104_07168

def screenA165100Rows06912_07168 : List CellEndpoint := screenA165100Rows06912_07040++screenA165100Rows07040_07168
theorem screenA165100Block06912_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06912 screenA165100Boundary07168 screenA165100Rows06912_07168 :=
  screenA165100Block06912_07040.append screenA165100Block07040_07168

def screenA165100Rows06656_07168 : List CellEndpoint := screenA165100Rows06656_06912++screenA165100Rows06912_07168
theorem screenA165100Block06656_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06656 screenA165100Boundary07168 screenA165100Rows06656_07168 :=
  screenA165100Block06656_06912.append screenA165100Block06912_07168

end V8.RealModel.ScreenGrid

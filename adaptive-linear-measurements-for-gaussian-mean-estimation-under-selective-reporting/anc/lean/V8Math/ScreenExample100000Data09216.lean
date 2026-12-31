import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows09216_09248 : List CellEndpoint := [
  ⟨3308134,3606934⟩,
  ⟨3308071,3606878⟩,
  ⟨3308009,3606822⟩,
  ⟨3307947,3606765⟩,
  ⟨3307885,3606709⟩,
  ⟨3307823,3606653⟩,
  ⟨3307761,3606597⟩,
  ⟨3307699,3606540⟩,
  ⟨3307637,3606484⟩,
  ⟨3307575,3606428⟩,
  ⟨3307513,3606371⟩,
  ⟨3307451,3606315⟩,
  ⟨3307389,3606259⟩,
  ⟨3307327,3606203⟩,
  ⟨3307265,3606146⟩,
  ⟨3307203,3606090⟩,
  ⟨3307141,3606034⟩,
  ⟨3307079,3605978⟩,
  ⟨3307017,3605921⟩,
  ⟨3306955,3605865⟩,
  ⟨3306893,3605809⟩,
  ⟨3306831,3605753⟩,
  ⟨3306769,3605696⟩,
  ⟨3306707,3605640⟩,
  ⟨3306645,3605584⟩,
  ⟨3306583,3605528⟩,
  ⟨3306521,3605472⟩,
  ⟨3306460,3605415⟩,
  ⟨3306398,3605359⟩,
  ⟨3306336,3605303⟩,
  ⟨3306274,3605247⟩,
  ⟨3306212,3605191⟩
]

theorem screenExample100000Block09216_09248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09216 screenExample100000Boundary09248 screenExample100000Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9216 screenExample100000Rows09216_09248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09248_09280 : List CellEndpoint := [
  ⟨3306150,3605135⟩,
  ⟨3306088,3605078⟩,
  ⟨3306026,3605022⟩,
  ⟨3305964,3604966⟩,
  ⟨3305902,3604910⟩,
  ⟨3305840,3604854⟩,
  ⟨3305779,3604798⟩,
  ⟨3305717,3604742⟩,
  ⟨3305655,3604685⟩,
  ⟨3305593,3604629⟩,
  ⟨3305531,3604573⟩,
  ⟨3305469,3604517⟩,
  ⟨3305407,3604461⟩,
  ⟨3305346,3604405⟩,
  ⟨3305284,3604349⟩,
  ⟨3305222,3604293⟩,
  ⟨3305160,3604237⟩,
  ⟨3305098,3604181⟩,
  ⟨3305036,3604124⟩,
  ⟨3304975,3604068⟩,
  ⟨3304913,3604012⟩,
  ⟨3304851,3603956⟩,
  ⟨3304789,3603900⟩,
  ⟨3304727,3603844⟩,
  ⟨3304666,3603788⟩,
  ⟨3304604,3603732⟩,
  ⟨3304542,3603676⟩,
  ⟨3304480,3603620⟩,
  ⟨3304419,3603564⟩,
  ⟨3304357,3603508⟩,
  ⟨3304295,3603452⟩,
  ⟨3304233,3603396⟩
]

theorem screenExample100000Block09248_09280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09248 screenExample100000Boundary09280 screenExample100000Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9248 screenExample100000Rows09248_09280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09280_09312 : List CellEndpoint := [
  ⟨3304172,3603340⟩,
  ⟨3304110,3603284⟩,
  ⟨3304048,3603228⟩,
  ⟨3303986,3603172⟩,
  ⟨3303925,3603116⟩,
  ⟨3303863,3603060⟩,
  ⟨3303801,3603004⟩,
  ⟨3303739,3602948⟩,
  ⟨3303678,3602892⟩,
  ⟨3303616,3602836⟩,
  ⟨3303554,3602780⟩,
  ⟨3303493,3602724⟩,
  ⟨3303431,3602668⟩,
  ⟨3303369,3602613⟩,
  ⟨3303308,3602557⟩,
  ⟨3303246,3602501⟩,
  ⟨3303184,3602445⟩,
  ⟨3303123,3602389⟩,
  ⟨3303061,3602333⟩,
  ⟨3302999,3602277⟩,
  ⟨3302938,3602221⟩,
  ⟨3302876,3602165⟩,
  ⟨3302814,3602109⟩,
  ⟨3302753,3602054⟩,
  ⟨3302691,3601998⟩,
  ⟨3302629,3601942⟩,
  ⟨3302568,3601886⟩,
  ⟨3302506,3601830⟩,
  ⟨3302445,3601774⟩,
  ⟨3302383,3601718⟩,
  ⟨3302321,3601663⟩,
  ⟨3302260,3601607⟩
]

theorem screenExample100000Block09280_09312 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09280 screenExample100000Boundary09312 screenExample100000Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9280 screenExample100000Rows09280_09312 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09312_09344 : List CellEndpoint := [
  ⟨3302198,3601551⟩,
  ⟨3302137,3601495⟩,
  ⟨3302075,3601439⟩,
  ⟨3302014,3601383⟩,
  ⟨3301952,3601328⟩,
  ⟨3301890,3601272⟩,
  ⟨3301829,3601216⟩,
  ⟨3301767,3601160⟩,
  ⟨3301706,3601104⟩,
  ⟨3301644,3601049⟩,
  ⟨3301583,3600993⟩,
  ⟨3301521,3600937⟩,
  ⟨3301460,3600881⟩,
  ⟨3301398,3600826⟩,
  ⟨3301337,3600770⟩,
  ⟨3301275,3600714⟩,
  ⟨3301214,3600658⟩,
  ⟨3301152,3600603⟩,
  ⟨3301091,3600547⟩,
  ⟨3301029,3600491⟩,
  ⟨3300968,3600435⟩,
  ⟨3300906,3600380⟩,
  ⟨3300845,3600324⟩,
  ⟨3300783,3600268⟩,
  ⟨3300722,3600213⟩,
  ⟨3300661,3600157⟩,
  ⟨3300599,3600101⟩,
  ⟨3300538,3600046⟩,
  ⟨3300476,3599990⟩,
  ⟨3300415,3599934⟩,
  ⟨3300353,3599879⟩,
  ⟨3300292,3599823⟩
]

theorem screenExample100000Block09312_09344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09312 screenExample100000Boundary09344 screenExample100000Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9312 screenExample100000Rows09312_09344 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09344_09376 : List CellEndpoint := [
  ⟨3300231,3599767⟩,
  ⟨3300169,3599712⟩,
  ⟨3300108,3599656⟩,
  ⟨3300046,3599600⟩,
  ⟨3299985,3599545⟩,
  ⟨3299924,3599489⟩,
  ⟨3299862,3599433⟩,
  ⟨3299801,3599378⟩,
  ⟨3299739,3599322⟩,
  ⟨3299678,3599266⟩,
  ⟨3299617,3599211⟩,
  ⟨3299555,3599155⟩,
  ⟨3299494,3599100⟩,
  ⟨3299433,3599044⟩,
  ⟨3299371,3598988⟩,
  ⟨3299310,3598933⟩,
  ⟨3299249,3598877⟩,
  ⟨3299187,3598822⟩,
  ⟨3299126,3598766⟩,
  ⟨3299065,3598711⟩,
  ⟨3299003,3598655⟩,
  ⟨3298942,3598599⟩,
  ⟨3298881,3598544⟩,
  ⟨3298819,3598488⟩,
  ⟨3298758,3598433⟩,
  ⟨3298697,3598377⟩,
  ⟨3298636,3598322⟩,
  ⟨3298574,3598266⟩,
  ⟨3298513,3598211⟩,
  ⟨3298452,3598155⟩,
  ⟨3298391,3598100⟩,
  ⟨3298329,3598044⟩
]

theorem screenExample100000Block09344_09376 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09344 screenExample100000Boundary09376 screenExample100000Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9344 screenExample100000Rows09344_09376 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09376_09408 : List CellEndpoint := [
  ⟨3298268,3597989⟩,
  ⟨3298207,3597933⟩,
  ⟨3298146,3597878⟩,
  ⟨3298084,3597822⟩,
  ⟨3298023,3597767⟩,
  ⟨3297962,3597711⟩,
  ⟨3297901,3597656⟩,
  ⟨3297839,3597600⟩,
  ⟨3297778,3597545⟩,
  ⟨3297717,3597490⟩,
  ⟨3297656,3597434⟩,
  ⟨3297595,3597379⟩,
  ⟨3297533,3597323⟩,
  ⟨3297472,3597268⟩,
  ⟨3297411,3597212⟩,
  ⟨3297350,3597157⟩,
  ⟨3297289,3597102⟩,
  ⟨3297227,3597046⟩,
  ⟨3297166,3596991⟩,
  ⟨3297105,3596935⟩,
  ⟨3297044,3596880⟩,
  ⟨3296983,3596825⟩,
  ⟨3296922,3596769⟩,
  ⟨3296861,3596714⟩,
  ⟨3296799,3596658⟩,
  ⟨3296738,3596603⟩,
  ⟨3296677,3596548⟩,
  ⟨3296616,3596492⟩,
  ⟨3296555,3596437⟩,
  ⟨3296494,3596382⟩,
  ⟨3296433,3596326⟩,
  ⟨3296372,3596271⟩
]

theorem screenExample100000Block09376_09408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09376 screenExample100000Boundary09408 screenExample100000Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9376 screenExample100000Rows09376_09408 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09408_09440 : List CellEndpoint := [
  ⟨3296310,3596216⟩,
  ⟨3296249,3596160⟩,
  ⟨3296188,3596105⟩,
  ⟨3296127,3596050⟩,
  ⟨3296066,3595994⟩,
  ⟨3296005,3595939⟩,
  ⟨3295944,3595884⟩,
  ⟨3295883,3595828⟩,
  ⟨3295822,3595773⟩,
  ⟨3295761,3595718⟩,
  ⟨3295700,3595663⟩,
  ⟨3295639,3595607⟩,
  ⟨3295578,3595552⟩,
  ⟨3295517,3595497⟩,
  ⟨3295456,3595442⟩,
  ⟨3295395,3595386⟩,
  ⟨3295334,3595331⟩,
  ⟨3295273,3595276⟩,
  ⟨3295212,3595221⟩,
  ⟨3295151,3595165⟩,
  ⟨3295090,3595110⟩,
  ⟨3295029,3595055⟩,
  ⟨3294968,3595000⟩,
  ⟨3294907,3594944⟩,
  ⟨3294846,3594889⟩,
  ⟨3294785,3594834⟩,
  ⟨3294724,3594779⟩,
  ⟨3294663,3594724⟩,
  ⟨3294602,3594668⟩,
  ⟨3294541,3594613⟩,
  ⟨3294480,3594558⟩,
  ⟨3294419,3594503⟩
]

theorem screenExample100000Block09408_09440 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09408 screenExample100000Boundary09440 screenExample100000Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9408 screenExample100000Rows09408_09440 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09440_09472 : List CellEndpoint := [
  ⟨3294358,3594448⟩,
  ⟨3294297,3594393⟩,
  ⟨3294236,3594337⟩,
  ⟨3294175,3594282⟩,
  ⟨3294115,3594227⟩,
  ⟨3294054,3594172⟩,
  ⟨3293993,3594117⟩,
  ⟨3293932,3594062⟩,
  ⟨3293871,3594007⟩,
  ⟨3293810,3593951⟩,
  ⟨3293749,3593896⟩,
  ⟨3293688,3593841⟩,
  ⟨3293627,3593786⟩,
  ⟨3293567,3593731⟩,
  ⟨3293506,3593676⟩,
  ⟨3293445,3593621⟩,
  ⟨3293384,3593566⟩,
  ⟨3293323,3593511⟩,
  ⟨3293262,3593456⟩,
  ⟨3293202,3593401⟩,
  ⟨3293141,3593345⟩,
  ⟨3293080,3593290⟩,
  ⟨3293019,3593235⟩,
  ⟨3292958,3593180⟩,
  ⟨3292897,3593125⟩,
  ⟨3292837,3593070⟩,
  ⟨3292776,3593015⟩,
  ⟨3292715,3592960⟩,
  ⟨3292654,3592905⟩,
  ⟨3292594,3592850⟩,
  ⟨3292533,3592795⟩,
  ⟨3292472,3592740⟩
]

theorem screenExample100000Block09440_09472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09440 screenExample100000Boundary09472 screenExample100000Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 9440 screenExample100000Rows09440_09472 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows09216_09280 : List CellEndpoint := screenExample100000Rows09216_09248++screenExample100000Rows09248_09280
theorem screenExample100000Block09216_09280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09216 screenExample100000Boundary09280 screenExample100000Rows09216_09280 :=
  screenExample100000Block09216_09248.append screenExample100000Block09248_09280

def screenExample100000Rows09280_09344 : List CellEndpoint := screenExample100000Rows09280_09312++screenExample100000Rows09312_09344
theorem screenExample100000Block09280_09344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09280 screenExample100000Boundary09344 screenExample100000Rows09280_09344 :=
  screenExample100000Block09280_09312.append screenExample100000Block09312_09344

def screenExample100000Rows09216_09344 : List CellEndpoint := screenExample100000Rows09216_09280++screenExample100000Rows09280_09344
theorem screenExample100000Block09216_09344 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09216 screenExample100000Boundary09344 screenExample100000Rows09216_09344 :=
  screenExample100000Block09216_09280.append screenExample100000Block09280_09344

def screenExample100000Rows09344_09408 : List CellEndpoint := screenExample100000Rows09344_09376++screenExample100000Rows09376_09408
theorem screenExample100000Block09344_09408 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09344 screenExample100000Boundary09408 screenExample100000Rows09344_09408 :=
  screenExample100000Block09344_09376.append screenExample100000Block09376_09408

def screenExample100000Rows09408_09472 : List CellEndpoint := screenExample100000Rows09408_09440++screenExample100000Rows09440_09472
theorem screenExample100000Block09408_09472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09408 screenExample100000Boundary09472 screenExample100000Rows09408_09472 :=
  screenExample100000Block09408_09440.append screenExample100000Block09440_09472

def screenExample100000Rows09344_09472 : List CellEndpoint := screenExample100000Rows09344_09408++screenExample100000Rows09408_09472
theorem screenExample100000Block09344_09472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09344 screenExample100000Boundary09472 screenExample100000Rows09344_09472 :=
  screenExample100000Block09344_09408.append screenExample100000Block09408_09472

def screenExample100000Rows09216_09472 : List CellEndpoint := screenExample100000Rows09216_09344++screenExample100000Rows09344_09472
theorem screenExample100000Block09216_09472 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary09216 screenExample100000Boundary09472 screenExample100000Rows09216_09472 :=
  screenExample100000Block09216_09344.append screenExample100000Block09344_09472

end V8.RealModel.ScreenGrid

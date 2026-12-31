import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows07168_07200 : List CellEndpoint := [
  ⟨3874650,4134558⟩,
  ⟨3874582,4134493⟩,
  ⟨3874514,4134429⟩,
  ⟨3874446,4134365⟩,
  ⟨3874378,4134301⟩,
  ⟨3874310,4134237⟩,
  ⟨3874242,4134173⟩,
  ⟨3874174,4134109⟩,
  ⟨3874106,4134045⟩,
  ⟨3874038,4133981⟩,
  ⟨3873970,4133917⟩,
  ⟨3873902,4133853⟩,
  ⟨3873834,4133789⟩,
  ⟨3873766,4133725⟩,
  ⟨3873698,4133661⟩,
  ⟨3873630,4133597⟩,
  ⟨3873562,4133533⟩,
  ⟨3873494,4133469⟩,
  ⟨3873426,4133405⟩,
  ⟨3873358,4133341⟩,
  ⟨3873290,4133277⟩,
  ⟨3873222,4133214⟩,
  ⟨3873154,4133150⟩,
  ⟨3873086,4133086⟩,
  ⟨3873019,4133022⟩,
  ⟨3872951,4132958⟩,
  ⟨3872883,4132894⟩,
  ⟨3872815,4132830⟩,
  ⟨3872747,4132766⟩,
  ⟨3872679,4132703⟩,
  ⟨3872611,4132639⟩,
  ⟨3872544,4132575⟩
]

theorem screenA482200Block07168_07200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary07200 screenA482200Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7168 screenA482200Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07200_07232 : List CellEndpoint := [
  ⟨3872476,4132511⟩,
  ⟨3872408,4132447⟩,
  ⟨3872340,4132383⟩,
  ⟨3872272,4132320⟩,
  ⟨3872205,4132256⟩,
  ⟨3872137,4132192⟩,
  ⟨3872069,4132128⟩,
  ⟨3872001,4132064⟩,
  ⟨3871933,4132001⟩,
  ⟨3871866,4131937⟩,
  ⟨3871798,4131873⟩,
  ⟨3871730,4131809⟩,
  ⟨3871663,4131746⟩,
  ⟨3871595,4131682⟩,
  ⟨3871527,4131618⟩,
  ⟨3871459,4131554⟩,
  ⟨3871392,4131491⟩,
  ⟨3871324,4131427⟩,
  ⟨3871256,4131363⟩,
  ⟨3871189,4131300⟩,
  ⟨3871121,4131236⟩,
  ⟨3871053,4131172⟩,
  ⟨3870986,4131109⟩,
  ⟨3870918,4131045⟩,
  ⟨3870851,4130981⟩,
  ⟨3870783,4130918⟩,
  ⟨3870715,4130854⟩,
  ⟨3870648,4130791⟩,
  ⟨3870580,4130727⟩,
  ⟨3870513,4130663⟩,
  ⟨3870445,4130600⟩,
  ⟨3870377,4130536⟩
]

theorem screenA482200Block07200_07232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07200 screenA482200Boundary07232 screenA482200Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7200 screenA482200Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07232_07264 : List CellEndpoint := [
  ⟨3870310,4130473⟩,
  ⟨3870242,4130409⟩,
  ⟨3870175,4130345⟩,
  ⟨3870107,4130282⟩,
  ⟨3870040,4130218⟩,
  ⟨3869972,4130155⟩,
  ⟨3869905,4130091⟩,
  ⟨3869837,4130028⟩,
  ⟨3869770,4129964⟩,
  ⟨3869702,4129901⟩,
  ⟨3869635,4129837⟩,
  ⟨3869567,4129774⟩,
  ⟨3869500,4129710⟩,
  ⟨3869432,4129647⟩,
  ⟨3869365,4129583⟩,
  ⟨3869297,4129520⟩,
  ⟨3869230,4129456⟩,
  ⟨3869163,4129393⟩,
  ⟨3869095,4129330⟩,
  ⟨3869028,4129266⟩,
  ⟨3868960,4129203⟩,
  ⟨3868893,4129139⟩,
  ⟨3868826,4129076⟩,
  ⟨3868758,4129013⟩,
  ⟨3868691,4128949⟩,
  ⟨3868623,4128886⟩,
  ⟨3868556,4128822⟩,
  ⟨3868489,4128759⟩,
  ⟨3868421,4128696⟩,
  ⟨3868354,4128632⟩,
  ⟨3868287,4128569⟩,
  ⟨3868219,4128506⟩
]

theorem screenA482200Block07232_07264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07232 screenA482200Boundary07264 screenA482200Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7232 screenA482200Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07264_07296 : List CellEndpoint := [
  ⟨3868152,4128442⟩,
  ⟨3868085,4128379⟩,
  ⟨3868018,4128316⟩,
  ⟨3867950,4128252⟩,
  ⟨3867883,4128189⟩,
  ⟨3867816,4128126⟩,
  ⟨3867748,4128063⟩,
  ⟨3867681,4127999⟩,
  ⟨3867614,4127936⟩,
  ⟨3867547,4127873⟩,
  ⟨3867480,4127810⟩,
  ⟨3867412,4127746⟩,
  ⟨3867345,4127683⟩,
  ⟨3867278,4127620⟩,
  ⟨3867211,4127557⟩,
  ⟨3867143,4127493⟩,
  ⟨3867076,4127430⟩,
  ⟨3867009,4127367⟩,
  ⟨3866942,4127304⟩,
  ⟨3866875,4127241⟩,
  ⟨3866808,4127177⟩,
  ⟨3866741,4127114⟩,
  ⟨3866673,4127051⟩,
  ⟨3866606,4126988⟩,
  ⟨3866539,4126925⟩,
  ⟨3866472,4126862⟩,
  ⟨3866405,4126799⟩,
  ⟨3866338,4126736⟩,
  ⟨3866271,4126672⟩,
  ⟨3866204,4126609⟩,
  ⟨3866137,4126546⟩,
  ⟨3866070,4126483⟩
]

theorem screenA482200Block07264_07296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07264 screenA482200Boundary07296 screenA482200Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7264 screenA482200Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07296_07328 : List CellEndpoint := [
  ⟨3866003,4126420⟩,
  ⟨3865936,4126357⟩,
  ⟨3865869,4126294⟩,
  ⟨3865801,4126231⟩,
  ⟨3865734,4126168⟩,
  ⟨3865667,4126105⟩,
  ⟨3865600,4126042⟩,
  ⟨3865533,4125979⟩,
  ⟨3865466,4125916⟩,
  ⟨3865400,4125853⟩,
  ⟨3865333,4125790⟩,
  ⟨3865266,4125727⟩,
  ⟨3865199,4125664⟩,
  ⟨3865132,4125601⟩,
  ⟨3865065,4125538⟩,
  ⟨3864998,4125475⟩,
  ⟨3864931,4125412⟩,
  ⟨3864864,4125349⟩,
  ⟨3864797,4125286⟩,
  ⟨3864730,4125223⟩,
  ⟨3864663,4125160⟩,
  ⟨3864596,4125097⟩,
  ⟨3864530,4125034⟩,
  ⟨3864463,4124971⟩,
  ⟨3864396,4124909⟩,
  ⟨3864329,4124846⟩,
  ⟨3864262,4124783⟩,
  ⟨3864195,4124720⟩,
  ⟨3864129,4124657⟩,
  ⟨3864062,4124594⟩,
  ⟨3863995,4124531⟩,
  ⟨3863928,4124469⟩
]

theorem screenA482200Block07296_07328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07296 screenA482200Boundary07328 screenA482200Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7296 screenA482200Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07328_07360 : List CellEndpoint := [
  ⟨3863861,4124406⟩,
  ⟨3863795,4124343⟩,
  ⟨3863728,4124280⟩,
  ⟨3863661,4124217⟩,
  ⟨3863594,4124155⟩,
  ⟨3863528,4124092⟩,
  ⟨3863461,4124029⟩,
  ⟨3863394,4123966⟩,
  ⟨3863327,4123903⟩,
  ⟨3863261,4123841⟩,
  ⟨3863194,4123778⟩,
  ⟨3863127,4123715⟩,
  ⟨3863060,4123652⟩,
  ⟨3862994,4123590⟩,
  ⟨3862927,4123527⟩,
  ⟨3862860,4123464⟩,
  ⟨3862794,4123402⟩,
  ⟨3862727,4123339⟩,
  ⟨3862660,4123276⟩,
  ⟨3862594,4123214⟩,
  ⟨3862527,4123151⟩,
  ⟨3862461,4123088⟩,
  ⟨3862394,4123026⟩,
  ⟨3862327,4122963⟩,
  ⟨3862261,4122900⟩,
  ⟨3862194,4122838⟩,
  ⟨3862128,4122775⟩,
  ⟨3862061,4122712⟩,
  ⟨3861994,4122650⟩,
  ⟨3861928,4122587⟩,
  ⟨3861861,4122525⟩,
  ⟨3861795,4122462⟩
]

theorem screenA482200Block07328_07360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07328 screenA482200Boundary07360 screenA482200Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7328 screenA482200Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07360_07392 : List CellEndpoint := [
  ⟨3861728,4122399⟩,
  ⟨3861662,4122337⟩,
  ⟨3861595,4122274⟩,
  ⟨3861529,4122212⟩,
  ⟨3861462,4122149⟩,
  ⟨3861396,4122087⟩,
  ⟨3861329,4122024⟩,
  ⟨3861263,4121962⟩,
  ⟨3861196,4121899⟩,
  ⟨3861130,4121836⟩,
  ⟨3861063,4121774⟩,
  ⟨3860997,4121711⟩,
  ⟨3860930,4121649⟩,
  ⟨3860864,4121586⟩,
  ⟨3860798,4121524⟩,
  ⟨3860731,4121462⟩,
  ⟨3860665,4121399⟩,
  ⟨3860598,4121337⟩,
  ⟨3860532,4121274⟩,
  ⟨3860465,4121212⟩,
  ⟨3860399,4121149⟩,
  ⟨3860333,4121087⟩,
  ⟨3860266,4121024⟩,
  ⟨3860200,4120962⟩,
  ⟨3860134,4120900⟩,
  ⟨3860067,4120837⟩,
  ⟨3860001,4120775⟩,
  ⟨3859935,4120713⟩,
  ⟨3859868,4120650⟩,
  ⟨3859802,4120588⟩,
  ⟨3859736,4120525⟩,
  ⟨3859669,4120463⟩
]

theorem screenA482200Block07360_07392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07360 screenA482200Boundary07392 screenA482200Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7360 screenA482200Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07392_07424 : List CellEndpoint := [
  ⟨3859603,4120401⟩,
  ⟨3859537,4120338⟩,
  ⟨3859471,4120276⟩,
  ⟨3859404,4120214⟩,
  ⟨3859338,4120151⟩,
  ⟨3859272,4120089⟩,
  ⟨3859206,4120027⟩,
  ⟨3859139,4119965⟩,
  ⟨3859073,4119902⟩,
  ⟨3859007,4119840⟩,
  ⟨3858941,4119778⟩,
  ⟨3858874,4119716⟩,
  ⟨3858808,4119653⟩,
  ⟨3858742,4119591⟩,
  ⟨3858676,4119529⟩,
  ⟨3858610,4119467⟩,
  ⟨3858543,4119404⟩,
  ⟨3858477,4119342⟩,
  ⟨3858411,4119280⟩,
  ⟨3858345,4119218⟩,
  ⟨3858279,4119156⟩,
  ⟨3858213,4119093⟩,
  ⟨3858147,4119031⟩,
  ⟨3858081,4118969⟩,
  ⟨3858014,4118907⟩,
  ⟨3857948,4118845⟩,
  ⟨3857882,4118783⟩,
  ⟨3857816,4118721⟩,
  ⟨3857750,4118658⟩,
  ⟨3857684,4118596⟩,
  ⟨3857618,4118534⟩,
  ⟨3857552,4118472⟩
]

theorem screenA482200Block07392_07424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07392 screenA482200Boundary07424 screenA482200Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7392 screenA482200Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07424_07456 : List CellEndpoint := [
  ⟨3857486,4118410⟩,
  ⟨3857420,4118348⟩,
  ⟨3857354,4118286⟩,
  ⟨3857288,4118224⟩,
  ⟨3857222,4118162⟩,
  ⟨3857156,4118100⟩,
  ⟨3857090,4118038⟩,
  ⟨3857024,4117975⟩,
  ⟨3856958,4117913⟩,
  ⟨3856892,4117851⟩,
  ⟨3856826,4117789⟩,
  ⟨3856760,4117727⟩,
  ⟨3856694,4117665⟩,
  ⟨3856628,4117603⟩,
  ⟨3856562,4117541⟩,
  ⟨3856496,4117479⟩,
  ⟨3856430,4117417⟩,
  ⟨3856364,4117355⟩,
  ⟨3856299,4117293⟩,
  ⟨3856233,4117232⟩,
  ⟨3856167,4117170⟩,
  ⟨3856101,4117108⟩,
  ⟨3856035,4117046⟩,
  ⟨3855969,4116984⟩,
  ⟨3855903,4116922⟩,
  ⟨3855837,4116860⟩,
  ⟨3855772,4116798⟩,
  ⟨3855706,4116736⟩,
  ⟨3855640,4116674⟩,
  ⟨3855574,4116612⟩,
  ⟨3855508,4116551⟩,
  ⟨3855442,4116489⟩
]

theorem screenA482200Block07424_07456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07424 screenA482200Boundary07456 screenA482200Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7424 screenA482200Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07456_07488 : List CellEndpoint := [
  ⟨3855377,4116427⟩,
  ⟨3855311,4116365⟩,
  ⟨3855245,4116303⟩,
  ⟨3855179,4116241⟩,
  ⟨3855114,4116179⟩,
  ⟨3855048,4116118⟩,
  ⟨3854982,4116056⟩,
  ⟨3854916,4115994⟩,
  ⟨3854851,4115932⟩,
  ⟨3854785,4115870⟩,
  ⟨3854719,4115809⟩,
  ⟨3854653,4115747⟩,
  ⟨3854588,4115685⟩,
  ⟨3854522,4115623⟩,
  ⟨3854456,4115562⟩,
  ⟨3854391,4115500⟩,
  ⟨3854325,4115438⟩,
  ⟨3854259,4115376⟩,
  ⟨3854194,4115315⟩,
  ⟨3854128,4115253⟩,
  ⟨3854062,4115191⟩,
  ⟨3853997,4115130⟩,
  ⟨3853931,4115068⟩,
  ⟨3853865,4115006⟩,
  ⟨3853800,4114944⟩,
  ⟨3853734,4114883⟩,
  ⟨3853669,4114821⟩,
  ⟨3853603,4114759⟩,
  ⟨3853538,4114698⟩,
  ⟨3853472,4114636⟩,
  ⟨3853406,4114575⟩,
  ⟨3853341,4114513⟩
]

theorem screenA482200Block07456_07488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07456 screenA482200Boundary07488 screenA482200Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7456 screenA482200Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07488_07520 : List CellEndpoint := [
  ⟨3853275,4114451⟩,
  ⟨3853210,4114390⟩,
  ⟨3853144,4114328⟩,
  ⟨3853079,4114266⟩,
  ⟨3853013,4114205⟩,
  ⟨3852948,4114143⟩,
  ⟨3852882,4114082⟩,
  ⟨3852817,4114020⟩,
  ⟨3852751,4113959⟩,
  ⟨3852686,4113897⟩,
  ⟨3852620,4113836⟩,
  ⟨3852555,4113774⟩,
  ⟨3852489,4113712⟩,
  ⟨3852424,4113651⟩,
  ⟨3852358,4113589⟩,
  ⟨3852293,4113528⟩,
  ⟨3852227,4113466⟩,
  ⟨3852162,4113405⟩,
  ⟨3852097,4113343⟩,
  ⟨3852031,4113282⟩,
  ⟨3851966,4113220⟩,
  ⟨3851900,4113159⟩,
  ⟨3851835,4113098⟩,
  ⟨3851770,4113036⟩,
  ⟨3851704,4112975⟩,
  ⟨3851639,4112913⟩,
  ⟨3851574,4112852⟩,
  ⟨3851508,4112790⟩,
  ⟨3851443,4112729⟩,
  ⟨3851378,4112668⟩,
  ⟨3851312,4112606⟩,
  ⟨3851247,4112545⟩
]

theorem screenA482200Block07488_07520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07488 screenA482200Boundary07520 screenA482200Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7488 screenA482200Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07520_07552 : List CellEndpoint := [
  ⟨3851182,4112483⟩,
  ⟨3851116,4112422⟩,
  ⟨3851051,4112361⟩,
  ⟨3850986,4112299⟩,
  ⟨3850920,4112238⟩,
  ⟨3850855,4112177⟩,
  ⟨3850790,4112115⟩,
  ⟨3850725,4112054⟩,
  ⟨3850659,4111993⟩,
  ⟨3850594,4111931⟩,
  ⟨3850529,4111870⟩,
  ⟨3850464,4111809⟩,
  ⟨3850398,4111747⟩,
  ⟨3850333,4111686⟩,
  ⟨3850268,4111625⟩,
  ⟨3850203,4111564⟩,
  ⟨3850138,4111502⟩,
  ⟨3850072,4111441⟩,
  ⟨3850007,4111380⟩,
  ⟨3849942,4111318⟩,
  ⟨3849877,4111257⟩,
  ⟨3849812,4111196⟩,
  ⟨3849747,4111135⟩,
  ⟨3849682,4111074⟩,
  ⟨3849616,4111012⟩,
  ⟨3849551,4110951⟩,
  ⟨3849486,4110890⟩,
  ⟨3849421,4110829⟩,
  ⟨3849356,4110768⟩,
  ⟨3849291,4110706⟩,
  ⟨3849226,4110645⟩,
  ⟨3849161,4110584⟩
]

theorem screenA482200Block07520_07552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07520 screenA482200Boundary07552 screenA482200Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7520 screenA482200Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07552_07584 : List CellEndpoint := [
  ⟨3849096,4110523⟩,
  ⟨3849031,4110462⟩,
  ⟨3848966,4110401⟩,
  ⟨3848901,4110340⟩,
  ⟨3848835,4110278⟩,
  ⟨3848770,4110217⟩,
  ⟨3848705,4110156⟩,
  ⟨3848640,4110095⟩,
  ⟨3848575,4110034⟩,
  ⟨3848510,4109973⟩,
  ⟨3848445,4109912⟩,
  ⟨3848380,4109851⟩,
  ⟨3848315,4109790⟩,
  ⟨3848250,4109729⟩,
  ⟨3848185,4109668⟩,
  ⟨3848120,4109607⟩,
  ⟨3848056,4109546⟩,
  ⟨3847991,4109485⟩,
  ⟨3847926,4109423⟩,
  ⟨3847861,4109362⟩,
  ⟨3847796,4109301⟩,
  ⟨3847731,4109240⟩,
  ⟨3847666,4109179⟩,
  ⟨3847601,4109119⟩,
  ⟨3847536,4109058⟩,
  ⟨3847471,4108997⟩,
  ⟨3847406,4108936⟩,
  ⟨3847342,4108875⟩,
  ⟨3847277,4108814⟩,
  ⟨3847212,4108753⟩,
  ⟨3847147,4108692⟩,
  ⟨3847082,4108631⟩
]

theorem screenA482200Block07552_07584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07552 screenA482200Boundary07584 screenA482200Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7552 screenA482200Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07584_07616 : List CellEndpoint := [
  ⟨3847017,4108570⟩,
  ⟨3846952,4108509⟩,
  ⟨3846888,4108448⟩,
  ⟨3846823,4108387⟩,
  ⟨3846758,4108326⟩,
  ⟨3846693,4108265⟩,
  ⟨3846628,4108205⟩,
  ⟨3846564,4108144⟩,
  ⟨3846499,4108083⟩,
  ⟨3846434,4108022⟩,
  ⟨3846369,4107961⟩,
  ⟨3846305,4107900⟩,
  ⟨3846240,4107840⟩,
  ⟨3846175,4107779⟩,
  ⟨3846110,4107718⟩,
  ⟨3846046,4107657⟩,
  ⟨3845981,4107596⟩,
  ⟨3845916,4107535⟩,
  ⟨3845852,4107475⟩,
  ⟨3845787,4107414⟩,
  ⟨3845722,4107353⟩,
  ⟨3845658,4107292⟩,
  ⟨3845593,4107232⟩,
  ⟨3845528,4107171⟩,
  ⟨3845464,4107110⟩,
  ⟨3845399,4107049⟩,
  ⟨3845334,4106989⟩,
  ⟨3845270,4106928⟩,
  ⟨3845205,4106867⟩,
  ⟨3845140,4106806⟩,
  ⟨3845076,4106746⟩,
  ⟨3845011,4106685⟩
]

theorem screenA482200Block07584_07616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07584 screenA482200Boundary07616 screenA482200Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7584 screenA482200Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07616_07648 : List CellEndpoint := [
  ⟨3844947,4106624⟩,
  ⟨3844882,4106564⟩,
  ⟨3844817,4106503⟩,
  ⟨3844753,4106442⟩,
  ⟨3844688,4106382⟩,
  ⟨3844624,4106321⟩,
  ⟨3844559,4106260⟩,
  ⟨3844495,4106200⟩,
  ⟨3844430,4106139⟩,
  ⟨3844366,4106079⟩,
  ⟨3844301,4106018⟩,
  ⟨3844236,4105957⟩,
  ⟨3844172,4105897⟩,
  ⟨3844107,4105836⟩,
  ⟨3844043,4105776⟩,
  ⟨3843978,4105715⟩,
  ⟨3843914,4105654⟩,
  ⟨3843850,4105594⟩,
  ⟨3843785,4105533⟩,
  ⟨3843721,4105473⟩,
  ⟨3843656,4105412⟩,
  ⟨3843592,4105352⟩,
  ⟨3843527,4105291⟩,
  ⟨3843463,4105231⟩,
  ⟨3843398,4105170⟩,
  ⟨3843334,4105109⟩,
  ⟨3843270,4105049⟩,
  ⟨3843205,4104989⟩,
  ⟨3843141,4104928⟩,
  ⟨3843076,4104868⟩,
  ⟨3843012,4104807⟩,
  ⟨3842948,4104747⟩
]

theorem screenA482200Block07616_07648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07616 screenA482200Boundary07648 screenA482200Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7616 screenA482200Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07648_07680 : List CellEndpoint := [
  ⟨3842883,4104686⟩,
  ⟨3842819,4104626⟩,
  ⟨3842755,4104565⟩,
  ⟨3842690,4104505⟩,
  ⟨3842626,4104444⟩,
  ⟨3842562,4104384⟩,
  ⟨3842497,4104324⟩,
  ⟨3842433,4104263⟩,
  ⟨3842369,4104203⟩,
  ⟨3842304,4104142⟩,
  ⟨3842240,4104082⟩,
  ⟨3842176,4104022⟩,
  ⟨3842112,4103961⟩,
  ⟨3842047,4103901⟩,
  ⟨3841983,4103840⟩,
  ⟨3841919,4103780⟩,
  ⟨3841855,4103720⟩,
  ⟨3841790,4103659⟩,
  ⟨3841726,4103599⟩,
  ⟨3841662,4103539⟩,
  ⟨3841598,4103478⟩,
  ⟨3841533,4103418⟩,
  ⟨3841469,4103358⟩,
  ⟨3841405,4103297⟩,
  ⟨3841341,4103237⟩,
  ⟨3841277,4103177⟩,
  ⟨3841212,4103117⟩,
  ⟨3841148,4103056⟩,
  ⟨3841084,4102996⟩,
  ⟨3841020,4102936⟩,
  ⟨3840956,4102876⟩,
  ⟨3840892,4102815⟩
]

theorem screenA482200Block07648_07680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07648 screenA482200Boundary07680 screenA482200Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 7648 screenA482200Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows07168_07232 : List CellEndpoint := screenA482200Rows07168_07200++screenA482200Rows07200_07232
theorem screenA482200Block07168_07232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary07232 screenA482200Rows07168_07232 :=
  screenA482200Block07168_07200.append screenA482200Block07200_07232

def screenA482200Rows07232_07296 : List CellEndpoint := screenA482200Rows07232_07264++screenA482200Rows07264_07296
theorem screenA482200Block07232_07296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07232 screenA482200Boundary07296 screenA482200Rows07232_07296 :=
  screenA482200Block07232_07264.append screenA482200Block07264_07296

def screenA482200Rows07168_07296 : List CellEndpoint := screenA482200Rows07168_07232++screenA482200Rows07232_07296
theorem screenA482200Block07168_07296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary07296 screenA482200Rows07168_07296 :=
  screenA482200Block07168_07232.append screenA482200Block07232_07296

def screenA482200Rows07296_07360 : List CellEndpoint := screenA482200Rows07296_07328++screenA482200Rows07328_07360
theorem screenA482200Block07296_07360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07296 screenA482200Boundary07360 screenA482200Rows07296_07360 :=
  screenA482200Block07296_07328.append screenA482200Block07328_07360

def screenA482200Rows07360_07424 : List CellEndpoint := screenA482200Rows07360_07392++screenA482200Rows07392_07424
theorem screenA482200Block07360_07424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07360 screenA482200Boundary07424 screenA482200Rows07360_07424 :=
  screenA482200Block07360_07392.append screenA482200Block07392_07424

def screenA482200Rows07296_07424 : List CellEndpoint := screenA482200Rows07296_07360++screenA482200Rows07360_07424
theorem screenA482200Block07296_07424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07296 screenA482200Boundary07424 screenA482200Rows07296_07424 :=
  screenA482200Block07296_07360.append screenA482200Block07360_07424

def screenA482200Rows07168_07424 : List CellEndpoint := screenA482200Rows07168_07296++screenA482200Rows07296_07424
theorem screenA482200Block07168_07424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary07424 screenA482200Rows07168_07424 :=
  screenA482200Block07168_07296.append screenA482200Block07296_07424

def screenA482200Rows07424_07488 : List CellEndpoint := screenA482200Rows07424_07456++screenA482200Rows07456_07488
theorem screenA482200Block07424_07488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07424 screenA482200Boundary07488 screenA482200Rows07424_07488 :=
  screenA482200Block07424_07456.append screenA482200Block07456_07488

def screenA482200Rows07488_07552 : List CellEndpoint := screenA482200Rows07488_07520++screenA482200Rows07520_07552
theorem screenA482200Block07488_07552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07488 screenA482200Boundary07552 screenA482200Rows07488_07552 :=
  screenA482200Block07488_07520.append screenA482200Block07520_07552

def screenA482200Rows07424_07552 : List CellEndpoint := screenA482200Rows07424_07488++screenA482200Rows07488_07552
theorem screenA482200Block07424_07552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07424 screenA482200Boundary07552 screenA482200Rows07424_07552 :=
  screenA482200Block07424_07488.append screenA482200Block07488_07552

def screenA482200Rows07552_07616 : List CellEndpoint := screenA482200Rows07552_07584++screenA482200Rows07584_07616
theorem screenA482200Block07552_07616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07552 screenA482200Boundary07616 screenA482200Rows07552_07616 :=
  screenA482200Block07552_07584.append screenA482200Block07584_07616

def screenA482200Rows07616_07680 : List CellEndpoint := screenA482200Rows07616_07648++screenA482200Rows07648_07680
theorem screenA482200Block07616_07680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07616 screenA482200Boundary07680 screenA482200Rows07616_07680 :=
  screenA482200Block07616_07648.append screenA482200Block07648_07680

def screenA482200Rows07552_07680 : List CellEndpoint := screenA482200Rows07552_07616++screenA482200Rows07616_07680
theorem screenA482200Block07552_07680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07552 screenA482200Boundary07680 screenA482200Rows07552_07680 :=
  screenA482200Block07552_07616.append screenA482200Block07616_07680

def screenA482200Rows07424_07680 : List CellEndpoint := screenA482200Rows07424_07552++screenA482200Rows07552_07680
theorem screenA482200Block07424_07680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07424 screenA482200Boundary07680 screenA482200Rows07424_07680 :=
  screenA482200Block07424_07552.append screenA482200Block07552_07680

def screenA482200Rows07168_07680 : List CellEndpoint := screenA482200Rows07168_07424++screenA482200Rows07424_07680
theorem screenA482200Block07168_07680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary07680 screenA482200Rows07168_07680 :=
  screenA482200Block07168_07424.append screenA482200Block07424_07680

end V8.RealModel.ScreenGrid

import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P15L761S36O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,10,1,11,4,12,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,7,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,1,1,0] [0],.corner [1,72057594037927936,8,9,2,5,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,6,7,12,0] [0],.corner [1,72057594037927936,8,9,2,10,1,6,4,7,12,2,1,5,1,1,10,1,0,0] [2,0,6,10,0,0,0],.corner [1,72057594037927936,8,9,2,10,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0]],[0,0,0,0,1,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,-8,-8159090380113836,0,-1,11790396253380733,2,-7,12916323731298582,-3,3537118876014220,0,-1,14148475504056880,0,3,4,-7,12916323731298582,-3,3537118876014220,0,-1,14148475504056880,-6,-5439393586742557,0,0,0,0,5,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,-8,-8159090380113836,0,-1,11790396253380733,2,-7,12916323731298582,-3,3537118876014220,0,-1,14148475504056880,0,0,0,0,6,0,-9,2152720621883097,-8,-6799241983428197,-3,5305678314021330,-8,-8159090380113836,0,-1,11790396253380733,4,-7,12916323731298582,-3,3537118876014220,0,-1,14148475504056880,-6,-5439393586742557,-2,106113566280426603]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L761S36O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 15 1072 1 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,8,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,15369454624453623]⟩
def localLedger : Ledger := fun key => if key = (15,1072,1,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15369454624453623),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S1O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 15 1072 3 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,8,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,15680832061538138]⟩
def localLedger : Ledger := fun key => if key = (15,1072,3,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15680832061538138),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S3O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,9,2,5,3,1,7,12,2,2,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,5,3,10,1,7,12,2,2,7,1,1,5,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-2,82238013867330617,1,4,5,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S5O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,12,2,0,4,1,1,2,1,0,0] [2,0,6,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,10,0,9,2,5,3,1,6,7,4,12,2,2,6,1,1,5,1,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0],.corner [1,72057594037927936,10,0,9,2,5,10,1,6,7,4,12,2,3,8,1,1,10,1,2,0,3,1,1,10,1,0,0,2,1,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-2,82238013867330617,1,4,5,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S6O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,9,2,5,3,1,7,12,2,2,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-2,82238013867330617,1,2,3,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S7O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,12,2,0,4,1,1,2,1,0,0] [2,0,6,12,0,0,0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,9,2,5,3,1,6,7,12,2,2,6,1,1,5,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-2,82238013867330617,1,2,3,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S8O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 10 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,17022646784307890,-5,4502177931040127]⟩
def localLedger : Ledger := fun key => if key = (15,1072,10,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4502177931040127,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17022646784307890),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S10O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,10,1,6,7,4,12,1,2,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,10,0,9,2,5,10,1,6,7,4,12,2,3,8,1,1,10,1,2,0,3,1,1,10,1,0,0,2,1,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,10,1,6,7,4,12,2,3,7,1,1,1,1,0,2,1,4,1,1,0,1,0,0] [6,0,0]],[0,1,2,3,-7,15069044353181679,-2,82238013867330617,4,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S11O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 12 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,17123166407414859,-5,4423070222001528]⟩
def localLedger : Ledger := fun key => if key = (15,1072,12,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4423070222001528,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17123166407414859),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S12O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 13 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,16157690483906695,-5,5024952893481533]⟩
def localLedger : Ledger := fun key => if key = (15,1072,13,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5024952893481533,8610882487532388),(-2719696793371279,0),(12916323731298582,16157690483906695),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S13O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,7,12,2,2,5,1,1,3,1,0,0] [0],.land 15 1072 15 0],[0,1,-5,913690292400926]⟩
def localLedger : Ledger := fun key => if key = (15,1072,15,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(913690292400926,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S15O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,9,2,5,3,1,6,7,12,2,2,6,1,1,5,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-2,82238013867330617,1,2,3,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1072S16O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,1,7,12,2,2,5,1,1,3,1,0,0] [0],.land 15 1072 17 0,.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,2,-7,12915252234875239,-5,900188140430099]⟩
def localLedger : Ledger := fun key => if key = (15,1072,17,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900188140430099,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915252234875239),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S17O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,6,7,12,2,2,6,1,1,3,1,0,0] [0],.land 15 1072 18 0],[0,1,0,-7,12916274732134637,-5,900190302157920]⟩
def localLedger : Ledger := fun key => if key = (15,1072,18,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900190302157920,4305441243766194),(-2719696793371279,0),(8610882487532388,12916274732134637),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S18O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 19 0],[0,1,-5,4343963233538870]⟩
def localLedger : Ledger := fun key => if key = (15,1072,19,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4343963233538870,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S19O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0015Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P15L761S36O0.localLedger,P15L761S36O0.packet,P15L761S36O0.box),(P15L1072S1O0.localLedger,P15L1072S1O0.packet,P15L1072S1O0.box),(P15L1072S3O0.localLedger,P15L1072S3O0.packet,P15L1072S3O0.box),(P15L1072S5O0.localLedger,P15L1072S5O0.packet,P15L1072S5O0.box),(P15L1072S6O0.localLedger,P15L1072S6O0.packet,P15L1072S6O0.box),(P15L1072S7O0.localLedger,P15L1072S7O0.packet,P15L1072S7O0.box),(P15L1072S8O0.localLedger,P15L1072S8O0.packet,P15L1072S8O0.box),(P15L1072S10O0.localLedger,P15L1072S10O0.packet,P15L1072S10O0.box),(P15L1072S11O0.localLedger,P15L1072S11O0.packet,P15L1072S11O0.box),(P15L1072S12O0.localLedger,P15L1072S12O0.packet,P15L1072S12O0.box),(P15L1072S13O0.localLedger,P15L1072S13O0.packet,P15L1072S13O0.box),(P15L1072S15O0.localLedger,P15L1072S15O0.packet,P15L1072S15O0.box),(P15L1072S16O0.localLedger,P15L1072S16O0.packet,P15L1072S16O0.box),(P15L1072S17O0.localLedger,P15L1072S17O0.packet,P15L1072S17O0.box),(P15L1072S18O0.localLedger,P15L1072S18O0.packet,P15L1072S18O0.box),(P15L1072S19O0.localLedger,P15L1072S19O0.packet,P15L1072S19O0.box)]
private theorem batchOK_Part0015Block0002 : CropRoute.batchPackets batchRows_Part0015Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P15L761S36O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L761S36O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S1O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S3O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S5O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S6O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S7O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S8O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S10O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S11O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S12O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S13O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S15O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S16O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S17O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S18O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S19O0

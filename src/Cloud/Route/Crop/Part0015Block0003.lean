import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P15L1072S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 20 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,16400817129646307,-5,4945845905018874]⟩
def localLedger : Ledger := fun key => if key = (15,1072,20,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4945845905018874,8610882487532388),(-2719696793371279,0),(12916323731298582,16400817129646307),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S20O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,3,10,1,6,7,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 1072 22 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,7,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,2,-7,16499726265526528,-5,4866738195980276]⟩
def localLedger : Ledger := fun key => if key = (15,1072,22,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4866738195980276,8610882487532388),(-2719696793371279,0),(12916323731298582,16499726265526528),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1072S22O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(82238013867330617,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,7,8,0] [0],.corner [1,72057594037927936,8,0,2,3,10,1,6,7,8,1,7,0] [0],.corner [1,72057594037927936,9,0,9,2,5,10,1,6,7,8,1,8,0] [0],.corner [1,72057594037927936,8,0,2,5,10,1,6,7,8,0] [0]],[0,1,2,-5,6458161865649291,0,3,-5,6458161865649291,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S0O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0],.land 15 1106 1 0],[0,1,-5,4547474055228309]⟩
def localLedger : Ledger := fun key => if key = (15,1106,1,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4547474055228309,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S1O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0],.land 15 1106 2 0,.corner [1,72057594037927936,7,0,2,10,1,6,7,8,0] [0]],[0,1,2,-7,15368930765744967,-5,4497347189935824]⟩
def localLedger : Ledger := fun key => if key = (15,1106,2,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4497347189935824,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15368930765744967),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S2O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0],.land 15 1106 3 0],[0,1,-5,4471943285157753]⟩
def localLedger : Ledger := fun key => if key = (15,1106,3,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4471943285157753,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S3O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,2,5,3,10,1,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,0] [0],.corner [1,72057594037927936,7,0,2,5,10,1,7,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,3,10,1,7,1,6,0] [0]],[0,1,2,-7,10763603109415485,-2,82238013867330617,0,3,4,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,0,5,2,-7,10763603109415485,-2,82238013867330617,0,5,2,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S4O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,7,12,2,0,3,1,1,2,1,0,0] [2,0,6,12,0,9,0,5,0,0,0],.corner [1,72057594037927936,9,0,2,3,10,1,6,7,4,12,2,0,4,1,1,2,1,0,2,1,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,2,5,3,10,1,6,7,4,2,0,4,1,1,2,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,7,4,2,0,3,1,1,2,1,0,0] [2,0,6,0,0]],[0,1,-1,2358079250676146,2,3,4,-7,10763603109415485,-2,82238013867330617,5,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S5O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,2,5,3,10,1,7,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,0] [0],.corner [1,72057594037927936,8,0,2,5,3,10,1,7,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,5,3,10,1,7,1,6,0] [0]],[0,1,2,-7,10763603109415485,-2,82238013867330617,0,3,4,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,0,5,2,-7,10763603109415485,-2,82238013867330617,0,5,2,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S6O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,2,5,3,10,1,6,7,12,2,0,4,1,1,2,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,2,3,10,1,6,7,12,1,5,0] [0],.corner [1,72057594037927936,9,0,2,5,3,10,1,6,7,12,2,0,5,1,1,2,1,2,1,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,8,0,2,5,3,10,1,6,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,0] [0]],[0,1,2,-7,10763603109415485,-2,82238013867330617,0,3,2,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,0,4,5,-7,10763603109415485,-2,82238013867330617,0,4,5,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S7O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 10 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0]],[0,1,2,-7,16916322201425226,-5,4765328661586938]⟩
def localLedger : Ledger := fun key => if key = (15,1106,10,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4765328661586938,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,16916322201425226),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S10O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,7,4,1,2,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,8,0,2,5,10,1,6,7,4,1,5,0] [0],.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0],.corner [1,72057594037927936,7,0,2,10,1,6,7,4,1,2,0] [6,2,0,10,0,0,0]],[0,1,2,3,-7,15069044353181679,-2,82238013867330617,1,4,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S11O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 12 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0]],[0,1,2,-7,17016843986260016,-5,4689797891516382]⟩
def localLedger : Ledger := fun key => if key = (15,1106,12,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4689797891516382,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17016843986260016),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S12O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 13 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0]],[0,1,2,-7,15412037059650336,-5,5264788668901432]⟩
def localLedger : Ledger := fun key => if key = (15,1106,13,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(5264788668901432,8610882487532388),(-2719696793371279,0),(12916323731298582,15412037059650336),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S13O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,3,10,1,6,7,8,2,0,4,1,1,2,1,0,0] [0],.land 15 1106 14 0],[0,1,-5,4396411794511257]⟩
def localLedger : Ledger := fun key => if key = (15,1106,14,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4396411794511257,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S14O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,3,10,1,7,0] [0],.land 15 1106 15 0],[0,1,-5,913727762349825]⟩
def localLedger : Ledger := fun key => if key = (15,1106,15,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(913727762349825,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S15O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0015Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P15L1072S20O0.localLedger,P15L1072S20O0.packet,P15L1072S20O0.box),(P15L1072S22O0.localLedger,P15L1072S22O0.packet,P15L1072S22O0.box),(P15L1106S0O0.localLedger,P15L1106S0O0.packet,P15L1106S0O0.box),(P15L1106S1O0.localLedger,P15L1106S1O0.packet,P15L1106S1O0.box),(P15L1106S2O0.localLedger,P15L1106S2O0.packet,P15L1106S2O0.box),(P15L1106S3O0.localLedger,P15L1106S3O0.packet,P15L1106S3O0.box),(P15L1106S4O0.localLedger,P15L1106S4O0.packet,P15L1106S4O0.box),(P15L1106S5O0.localLedger,P15L1106S5O0.packet,P15L1106S5O0.box),(P15L1106S6O0.localLedger,P15L1106S6O0.packet,P15L1106S6O0.box),(P15L1106S7O0.localLedger,P15L1106S7O0.packet,P15L1106S7O0.box),(P15L1106S10O0.localLedger,P15L1106S10O0.packet,P15L1106S10O0.box),(P15L1106S11O0.localLedger,P15L1106S11O0.packet,P15L1106S11O0.box),(P15L1106S12O0.localLedger,P15L1106S12O0.packet,P15L1106S12O0.box),(P15L1106S13O0.localLedger,P15L1106S13O0.packet,P15L1106S13O0.box),(P15L1106S14O0.localLedger,P15L1106S14O0.packet,P15L1106S14O0.box),(P15L1106S15O0.localLedger,P15L1106S15O0.packet,P15L1106S15O0.box)]
private theorem batchOK_Part0015Block0003 : CropRoute.batchPackets batchRows_Part0015Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P15L1072S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S20O0
namespace FifthStrict.CloudRoute.Crop.P15L1072S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1072S22O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S0O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S1O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S2O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S3O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S4O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S5O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S6O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S7O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S10O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S11O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S12O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S13O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S14O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S15O0

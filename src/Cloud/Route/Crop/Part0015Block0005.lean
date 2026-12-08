import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P15L2401S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(0,3537118876014220),(-10878787173485114,-5439393586742557),(12916323731298582,13992684042240130),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,1,6,4,0] [0],.corner [1,72057594037927936,7,0,5,10,1,6,4,12,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,10,1,6,4,12,9,1,1,0] [0],.corner [1,72057594037927936,4,0,10,1,4,0] [0],.land 15 2401 1 0,.corner [1,72057594037927936,7,0,10,1,6,4,7,12,1,1,0] [0],.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0]],[0,1,2,3,4,-9,3140479635771549,-8,-3163440788111736,5,-7,14717761420518960,-7,13230066819195363,6,-6,-3342948504651200,3,-5,13675340236369276,-4,-7099650993692243]⟩
def localLedger : Ledger := fun key => if key = (15,2401,1,0) then some [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(0,3537118876014220),(-7099650993692243,-5439393586742557),(12916323731298582,13675340236369276),(-5439393586742557,-3342948504651200),(13230066819195363,14717761420518960),(-3163440788111736,0),(3140479635771549,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2401S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2471S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14530864197710904),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,5,10,1,4,8,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,9,0,5,10,1,4,12,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,9,9,0,2,5,10,1,6,4,12,2,1,6,1,1,2,1,2,2,5,1,1,10,1,0,0,0] [0],.land 15 2471 0 0,.corner [1,72057594037927936,7,9,0,5,10,1,4,12,2,2,5,1,1,10,1,0,0] [6,0,9,0,12,0,10,0,0]],[0,1,2,3,-8,-8593072012014034,-7,15345791631147507,-6,-15313896057722559,4,-5,14173771981816848]⟩
def localLedger : Ledger := fun key => if key = (15,2471,0,0) then some [(16506554754733027,17685594380071100),(84890853024341283,91965090776369723),(0,7074237752028440),(-16318180760227671,-13598483966856393),(13992684042240130,14173771981816848),(-15313896057722559,-10878787173485114),(15345791631147507,17221764975064777),(-8593072012014034,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2471S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,1,11,7,8,1,1,0] [0],.land 15 2519 0 0,.corner [1,72057594037927936,7,0,2,5,1,11,7,8,1,3,0] [0]],[0,1,2,-9,3791417676120695,-5,4744163905066118]⟩
def localLedger : Ledger := fun key => if key = (15,2519,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4744163905066118,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,3791417676120695)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2519S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 15 2519 1 0],[0,1,-5,4744139405484145]⟩
def localLedger : Ledger := fun key => if key = (15,2519,1,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4744139405484145,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2519S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,1,11,7,12,2,2,6,1,1,5,1,0,0] [0],.land 15 2519 2 0],[0,1,-5,4606259361020391]⟩
def localLedger : Ledger := fun key => if key = (15,2519,2,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4606259361020391,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2519S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2529S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2529 0 0,.corner [1,72057594037927936,8,0,9,5,1,11,4,7,12,2,3,7,1,1,11,1,0,0] [0]],[0,1,-5,8118303259872577]⟩
def localLedger : Ledger := fun key => if key = (15,2529,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8118303259872577),(-10878787173485114,-8159090380113836),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2529S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2537 0 0,.corner [1,72057594037927936,8,0,2,5,1,11,4,7,8,2,0,4,1,1,2,1,0,0] [0]],[0,1,-9,3957934129031062]⟩
def localLedger : Ledger := fun key => if key = (15,2537,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11301783264886259,11839963420357033),(-2719696793371279,0),(0,3957934129031062)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2537S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,11,7,8,2,2,6,1,1,3,1,0,0] [0],.land 15 2537 1 0],[0,1,-5,4605306039051269]⟩
def localLedger : Ledger := fun key => if key = (15,2537,1,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4605306039051269,8610882487532388),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2537S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,5,3,1,11,7,8,2,2,6,1,1,5,1,0,2,2,5,1,1,0,1,0,0] [0],.land 15 2537 2 0],[0,1,-5,4427610571001858]⟩
def localLedger : Ledger := fun key => if key = (15,2537,2,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4427610571001858,8610882487532388),(-10878787173485114,-8159090380113836),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2537S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,11,7,8,2,2,6,1,1,3,1,0,0] [0],.land 15 2552 0 0],[0,1,-5,4785543699018338]⟩
def localLedger : Ledger := fun key => if key = (15,2552,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4785543699018338,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2552S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2826S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2826 0 0,.corner [1,72057594037927936,7,0,9,5,1,11,4,8,2,2,5,1,1,1,1,0,0] [0]],[0,1,-5,10724679038268078]⟩
def localLedger : Ledger := fun key => if key = (15,2826,0,0) then some [(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10724679038268078),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2826S0O0
namespace FifthStrict.CloudRoute.Crop.P15L3108S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 3108 4 0,.corner [1,72057594037927936,6,9,1,6,4,7,12,2,2,5,1,1,4,1,0,0] [0]],[0,1,-7,17111377064454314]⟩
def localLedger : Ledger := fun key => if key = (15,3108,4,0) then some [(0,9432317002704587),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17111377064454314),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L3108S4O0
namespace FifthStrict.CloudRoute.Crop.P15L3635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,15327515129394953),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,5,1,11,4,2,0,4,1,1,9,1,0,0] [0],.land 15 3635 0 0,.corner [3,30294952039151616,6,4,0,9,2,10,1,2,0,3,1,1,0,1,0,0,34572078091641600,7,2,1,11,4,12,0,9,2,0,3,1,1,1,1,0,0,7190563907134720,6,0,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0]],[0,1,2,-9,3869180790454546,-7,5380962804313141,0,-5,6785716953171262]⟩
def localLedger : Ledger := fun key => if key = (15,3635,0,0) then some [(14148475504056880,15327515129394953),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6785716953171262),(-13598483966856393,-10878787173485114),(5380962804313141,8610882487532388),(-5439393586742557,-2719696793371279),(0,3869180790454546)] else (none)
end FifthStrict.CloudRoute.Crop.P15L3635S0O0
namespace FifthStrict.CloudRoute.Crop.P15L3635S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,1,11,6,7,8,2,2,6,1,1,1,1,0,0] [0],.land 15 3635 5 0],[0,1,-5,4733413632611599]⟩
def localLedger : Ledger := fun key => if key = (15,3635,5,0) then some [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4733413632611599,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L3635S5O0
namespace FifthStrict.CloudRoute.Crop.P15L3644S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,30592274221963520,7,0,9,2,10,1,11,4,2,2,6,1,1,10,1,0,0,24780340385999872,6,2,1,11,4,12,0,2,0,3,1,1,1,1,0,0,16684979429964544,6,4,0,9,2,10,1,2,0,3,1,1,0,1,0,0] [4,9,1,0,0,0,0],.land 15 3644 3 0],[0,1,-5,4571152901205113]⟩
def localLedger : Ledger := fun key => if key = (15,3644,3,0) then some [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4571152901205113,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L3644S3O0
namespace FifthStrict.CloudRoute.Crop.P15L3644S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,7,2,2,5,1,1,1,1,0,0] [0],.land 15 3644 7 0,.corner [1,72057594037927936,7,0,9,2,1,6,7,4,2,3,6,1,1,6,1,0,0] [0]],[0,1,2,-7,15333912936770355,-5,6065586328723136]⟩
def localLedger : Ledger := fun key => if key = (15,3644,7,0) then some [(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6065586328723136,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15333912936770355),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L3644S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0015Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P15L2401S1O0.localLedger,P15L2401S1O0.packet,P15L2401S1O0.box),(P15L2471S0O0.localLedger,P15L2471S0O0.packet,P15L2471S0O0.box),(P15L2519S0O0.localLedger,P15L2519S0O0.packet,P15L2519S0O0.box),(P15L2519S1O0.localLedger,P15L2519S1O0.packet,P15L2519S1O0.box),(P15L2519S2O0.localLedger,P15L2519S2O0.packet,P15L2519S2O0.box),(P15L2529S0O0.localLedger,P15L2529S0O0.packet,P15L2529S0O0.box),(P15L2537S0O0.localLedger,P15L2537S0O0.packet,P15L2537S0O0.box),(P15L2537S1O0.localLedger,P15L2537S1O0.packet,P15L2537S1O0.box),(P15L2537S2O0.localLedger,P15L2537S2O0.packet,P15L2537S2O0.box),(P15L2552S0O0.localLedger,P15L2552S0O0.packet,P15L2552S0O0.box),(P15L2826S0O0.localLedger,P15L2826S0O0.packet,P15L2826S0O0.box),(P15L3108S4O0.localLedger,P15L3108S4O0.packet,P15L3108S4O0.box),(P15L3635S0O0.localLedger,P15L3635S0O0.packet,P15L3635S0O0.box),(P15L3635S5O0.localLedger,P15L3635S5O0.packet,P15L3635S5O0.box),(P15L3644S3O0.localLedger,P15L3644S3O0.packet,P15L3644S3O0.box),(P15L3644S7O0.localLedger,P15L3644S7O0.packet,P15L3644S7O0.box)]
private theorem batchOK_Part0015Block0005 : CropRoute.batchPackets batchRows_Part0015Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P15L2401S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2401S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2471S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2471S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2519S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2519S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2519S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2519S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2529S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2529S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2537S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2537S1O0
namespace FifthStrict.CloudRoute.Crop.P15L2537S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2537S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2552S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2552S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2826S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2826S0O0
namespace FifthStrict.CloudRoute.Crop.P15L3108S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L3108S4O0
namespace FifthStrict.CloudRoute.Crop.P15L3635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L3635S0O0
namespace FifthStrict.CloudRoute.Crop.P15L3635S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L3635S5O0
namespace FifthStrict.CloudRoute.Crop.P15L3644S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L3644S3O0
namespace FifthStrict.CloudRoute.Crop.P15L3644S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L3644S7O0

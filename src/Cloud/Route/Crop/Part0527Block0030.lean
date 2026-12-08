import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2491S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,10,1,11,4,5,2,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,4,5,2,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,1,11,4,5,2,2,1,3,1,1,1,1,0,2,0,2,1,1,4,1,0,0] [0],.land 527 2491 9 0,.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,1,2,-3,10611356628042660,1,3,-9,1093646207175307,-7,14441066024020839,-6,-14975611594448341,4,-5,11528801435478693]⟩
def localLedger : Ledger := fun key => if key = (527,2491,9,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11528801435478693),(-14975611594448341,-13598483966856393),(14441066024020839,15069044353181679),(-5439393586742557,-2719696793371279),(1093646207175307,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,1,11,4,5,2,2,2,6,1,1,1,1,0,0] [0],.land 527 2491 10 0,.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,0,1,-7,13017657605218180,-6,-16135088898960759,2,-5,12376717556041798]⟩
def localLedger : Ledger := fun key => if key = (527,2491,10,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12376717556041798),(-16135088898960759,-13598483966856393),(13017657605218180,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,1,11,4,5,6,2,2,1,5,1,1,1,1,0,0] [0],.land 527 2491 12 0,.corner [1,72057594037927936,5,0,1,11,4,5,0] [0],.corner [1,72057594037927936,5,0,9,1,11,5,0] [0],.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,1,2,-9,3735383529268981,3,-7,16532786289671129,-6,-16311407346388105,4,-5,12518047718108088]⟩
def localLedger : Ledger := fun key => if key = (527,2491,12,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12518047718108088),(-16311407346388105,-13598483966856393),(15069044353181679,16532786289671129),(-2719696793371279,0),(2152720621883097,3735383529268981)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2491 17 0,.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,1,-5,12455261774695020]⟩
def localLedger : Ledger := fun key => if key = (527,2491,17,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12455261774695020),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2491 18 0,.corner [1,72057594037927936,7,0,9,1,11,8,5,2,2,1,5,1,1,1,1,0,0] [0]],[0,1,-7,16748570681353049]⟩
def localLedger : Ledger := fun key => if key = (527,2491,18,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16748570681353049),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,1,11,4,5,9,1,1,0] [0],.land 527 2491 19 0,.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,0,1,-7,13017641752547491,-6,-16135100428175805,2,-5,12376721879497440]⟩
def localLedger : Ledger := fun key => if key = (527,2491,19,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12376721879497440),(-16135100428175805,-13598483966856393),(13017641752547491,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S19O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,1,11,4,5,2,2,1,4,1,1,1,1,0,0] [0],.land 527 2491 21 0,.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,0,1,0,-9,5875421294025463,-7,13179568136717642,-6,-15927875037513711,2,-5,12325612148622279]⟩
def localLedger : Ledger := fun key => if key = (527,2491,21,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12325612148622279),(-15927875037513711,-13598483966856393),(13179568136717642,15069044353181679),(-2719696793371279,0),(4305441243766194,5875421294025463)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S21O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2491 22 0,.corner [1,72057594037927936,3,0,1,5,0] [0]],[0,1,-7,17083572200642899]⟩
def localLedger : Ledger := fun key => if key = (527,2491,22,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17083572200642899),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S22O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,1,11,5,9,2,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0],.corner [1,72057594037927936,4,0,1,11,5,0] [0],.corner [1,72057594037927936,5,0,1,11,5,2,0] [0]],[0,1,-5,11839963420357033,2,-3,1768559438007110,3,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2491S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,1,11,4,5,9,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,5,0,1,11,4,5,0] [0],.corner [1,72057594037927936,5,0,9,1,11,5,0] [0],.corner [1,72057594037927936,6,0,7,1,11,4,5,0] [0],.land 527 2491 28 0,.corner [1,72057594037927936,8,9,0,7,1,11,4,5,12,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,1,11,5,9,0] [0],.corner [1,72057594037927936,4,0,1,11,5,0] [0],.corner [1,72057594037927936,6,1,8,4,5,0,7,2,1,4,1,1,4,1,0,0] [0]],[0,1,-3,8842797190035550,2,-3,10611356628042660,3,4,5,-9,4651507206620569,3,-8,-4835432053674557,6,7,-3,8842797190035550,2,-3,10611356628042660,-7,15478742936179067,-7,15174825621805298,-6,-14044260706324659,8,-5,11169702415590679]⟩
def localLedger : Ledger := fun key => if key = (527,2491,28,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11169702415590679),(-14044260706324659,-13598483966856393),(15174825621805298,15478742936179067),(-5439393586742557,-4835432053674557),(4305441243766194,4651507206620569)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2491S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2492S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,1,11,4,5,0] [0],.corner [1,72057594037927936,7,0,9,10,1,11,4,5,0] [0],.land 527 2492 3 0,.corner [1,72057594037927936,7,0,2,7,1,8,4,5,0] [0]],[0,1,2,-9,753042930524948,-7,13062187757181738,3,-5,10272439813478519]⟩
def localLedger : Ledger := fun key => if key = (527,2492,3,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10272439813478519),(-16318180760227671,-14958332363542032),(13062187757181738,15069044353181679),(-5439393586742557,-2719696793371279),(753042930524948,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2492S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,8,5,6,1,2,0] [0],.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 527 2493 0 0],[0,1,2,-9,3019078442488329,0,-7,16156151333698045,-5,9207713201094393]⟩
def localLedger : Ledger := fun key => if key = (527,2493,0,0) then some [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9207713201094393,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16156151333698045),(-4079545190056918,-2719696793371279),(3019078442488329,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2493S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,2,10,1,8,5,1,3,0] [0],.land 527 2493 1 0],[0,0,1,-9,3095229628443552,0,-7,15740525293015098,-5,9266911396900313]⟩
def localLedger : Ledger := fun key => if key = (527,2493,1,0) then some [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9266911396900313,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15740525293015098),(-5439393586742557,-4079545190056918),(3095229628443552,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2493S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,11,5,0] [0],.land 527 2493 4 0],[0,1,0,-7,16149607063007521,-5,8627958696167496]⟩
def localLedger : Ledger := fun key => if key = (527,2493,4,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8627958696167496,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16149607063007521),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2493S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,11,5,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-3,8842797190035550]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2493S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2493 6 0,.corner [1,72057594037927936,7,0,2,1,11,8,5,9,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,16833520820116243]⟩
def localLedger : Ledger := fun key => if key = (527,2493,6,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16833520820116243),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2493S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0030 : List (Ledger × CropRoute.Packet × Box) := [(P527L2491S9O0.localLedger,P527L2491S9O0.packet,P527L2491S9O0.box),(P527L2491S10O0.localLedger,P527L2491S10O0.packet,P527L2491S10O0.box),(P527L2491S12O0.localLedger,P527L2491S12O0.packet,P527L2491S12O0.box),(P527L2491S17O0.localLedger,P527L2491S17O0.packet,P527L2491S17O0.box),(P527L2491S18O0.localLedger,P527L2491S18O0.packet,P527L2491S18O0.box),(P527L2491S19O0.localLedger,P527L2491S19O0.packet,P527L2491S19O0.box),(P527L2491S21O0.localLedger,P527L2491S21O0.packet,P527L2491S21O0.box),(P527L2491S22O0.localLedger,P527L2491S22O0.packet,P527L2491S22O0.box),(P527L2491S27O0.localLedger,P527L2491S27O0.packet,P527L2491S27O0.box),(P527L2491S28O0.localLedger,P527L2491S28O0.packet,P527L2491S28O0.box),(P527L2492S3O0.localLedger,P527L2492S3O0.packet,P527L2492S3O0.box),(P527L2493S0O0.localLedger,P527L2493S0O0.packet,P527L2493S0O0.box),(P527L2493S1O0.localLedger,P527L2493S1O0.packet,P527L2493S1O0.box),(P527L2493S4O0.localLedger,P527L2493S4O0.packet,P527L2493S4O0.box),(P527L2493S5O0.localLedger,P527L2493S5O0.packet,P527L2493S5O0.box),(P527L2493S6O0.localLedger,P527L2493S6O0.packet,P527L2493S6O0.box)]
private theorem batchOK_Part0527Block0030 : CropRoute.batchPackets batchRows_Part0527Block0030 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2491S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S19O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S21O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S22O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2491S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2491S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2492S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2492S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0030 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0030 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S6O0

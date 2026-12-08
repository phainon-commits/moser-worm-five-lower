import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P15L4162S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,4,7,8,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,7,8,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,8,9,1,4,7,0] [0],.corner [1,72057594037927936,6,9,5,1,4,7,8,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,1,6,4,7,8,0] [0],.corner [1,72057594037927936,5,9,1,4,7,8,0] [0],.corner [1,72057594037927936,7,9,2,10,1,4,7,8,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,7,8,0] [5,0,0],.corner [1,72057594037927936,6,9,1,11,4,7,8,0] [0]],[0,1,-5,11839963420357033,2,-1,17685594380071100,3,4,5,-7,15069044353181679,6,-5,11301783264886259,-6,-19037877553598949,6,-5,11839963420357033,2,-1,17685594380071100,-3,10611356628042660,7,1,-5,11839963420357033,2,-1,17685594380071100,3,8,9,-8,-6799241983428197,6,-5,11032693187150872,2,-1,17096074567402063,5,-7,15069044353181679,6,-5,11301783264886259,-6,-19037877553598949,6,-5,11839963420357033,2,-1,17685594380071100,-3,10611356628042660,-2,95502209652383943]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L4162S8O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,8,0] [0],.land 15 4162 11 0,.corner [3,24632179620618240,4,0,2,1,4,0,22262382189975552,5,9,5,1,4,8,0,25163032227334144,5,9,5,10,1,4,0] [0],.corner [1,72057594037927936,4,9,1,11,4,0] [0]],[0,1,-7,10783806617631839,0,2,3,-3,10611356628042660,-2,102576447404412383,-5,11611899694075112]⟩
def localLedger : Ledger := fun key => if key = (15,4162,11,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11611899694075112),(-21757574346970227,-16318180760227671),(10783806617631839,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S11O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,8,9,5,1,4,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,9,5,1,4,7,8,1,1,0] [0],.land 15 4162 12 0,.corner [1,72057594037927936,5,9,5,1,4,8,0] [0],.corner [1,72057594037927936,6,9,5,10,1,4,8,2,1,4,1,1,10,1,0,0] [6,0,5,0,10,0,2,8,0,0,0]],[0,1,2,-7,10629055008100045,-6,-21581300575251184,3,4,3,-3,10611356628042660,-2,102576447404412383,-5,11703804831814847]⟩
def localLedger : Ledger := fun key => if key = (15,4162,12,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11703804831814847),(-21581300575251184,-16318180760227671),(10629055008100045,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S12O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,9,5,1,4,0] [0],.land 15 4162 13 0],[0,1,-7,9107233209664145]⟩
def localLedger : Ledger := fun key => if key = (15,4162,13,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9107233209664145,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S13O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,7,0] [0],.land 15 4162 14 0],[0,1,-7,9205248110802356]⟩
def localLedger : Ledger := fun key => if key = (15,4162,14,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9205248110802356,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S14O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 15 4162 18 0,.corner [1,72057594037927936,7,9,10,1,6,4,7,8,2,0,3,1,1,10,1,0,0] [0]],[0,1,-7,17056995918809830]⟩
def localLedger : Ledger := fun key => if key = (15,4162,18,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17056995918809830),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S18O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 15 4162 20 0,.corner [1,72057594037927936,7,9,10,1,6,7,4,8,2,0,3,1,1,10,1,0,0] [0]],[0,1,-7,16934995206344214]⟩
def localLedger : Ledger := fun key => if key = (15,4162,20,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16934995206344214),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S20O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,6,4,0] [0],.corner [1,72057594037927936,5,9,2,1,6,4,0] [0],.land 15 4162 21 0],[0,1,0,2,-9,65372090463088,0,-7,15043980560247468,-5,11228082037128326,-4,-20226787142684128]⟩
def localLedger : Ledger := fun key => if key = (15,4162,21,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-20226787142684128,-16318180760227671),(11228082037128326,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15043980560247468),(-8159090380113836,-5439393586742557),(65372090463088,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S21O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 15 4162 22 0,.corner [1,72057594037927936,5,9,10,1,6,4,0] [0]],[0,1,-7,15876943288895822]⟩
def localLedger : Ledger := fun key => if key = (15,4162,22,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15876943288895822),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S22O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,1,4,7,8,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,5,1,4,7,12,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,9,2,5,10,1,4,7,12,2,1,5,1,1,5,1,0,0] [0],.land 15 4162 23 0,.corner [1,72057594037927936,5,9,5,1,4,7,0] [0]],[0,1,2,3,-8,-7660839859515268,-7,12371791698913364,-6,-17479312507099199,4,-5,11255652713759119,4,-4,-15210654819288777]⟩
def localLedger : Ledger := fun key => if key = (15,4162,23,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-15210654819288777),(10763603109415485,11255652713759119),(-17479312507099199,-16318180760227671),(12371791698913364,12916323731298582),(-7660839859515268,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S23O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,7,0] [0],.land 15 4162 24 0],[0,1,-7,10319924326797632]⟩
def localLedger : Ledger := fun key => if key = (15,4162,24,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10319924326797632,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S24O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,8,9,10,1,4,7,1,4,0] [0],.land 15 4162 25 0],[0,1,-6,-21670973368727624]⟩
def localLedger : Ledger := fun key => if key = (15,4162,25,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-21670973368727624,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S25O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,12,0] [0],.land 15 4162 26 0,.corner [3,25178778350259968,4,0,2,1,4,0,24014079319444480,5,9,5,1,4,12,0,22864736368223488,5,9,5,10,1,4,0] [0],.corner [1,72057594037927936,5,9,5,1,4,12,0] [6,0,0]],[0,1,-7,10763455391347707,0,2,3,-3,10611356628042660,-2,102576447404412383,-5,11533403754009895]⟩
def localLedger : Ledger := fun key => if key = (15,4162,26,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11533403754009895),(-16318180760227671,-10878787173485114),(10763455391347707,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S26O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,1,4,7,12,1,1,0] [0],.land 15 4162 27 0,.corner [1,72057594037927936,5,9,5,1,4,12,0] [6,0,9,0,2,8,0,12,0,0,0]],[0,1,-7,10563509979411265,2,-5,11661020635354827]⟩
def localLedger : Ledger := fun key => if key = (15,4162,27,0) then some [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11661020635354827),(-16318180760227671,-10878787173485114),(10563509979411265,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S27O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,12,0] [0],.land 15 4162 28 0],[0,1,-7,9169317312111283]⟩
def localLedger : Ledger := fun key => if key = (15,4162,28,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9169317312111283,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S28O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,5,1,4,7,12,1,1,0] [0],.land 15 4162 29 0],[0,1,-7,9168491532083609]⟩
def localLedger : Ledger := fun key => if key = (15,4162,29,0) then some [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9168491532083609,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L4162S29O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0015Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P15L4162S8O0.localLedger,P15L4162S8O0.packet,P15L4162S8O0.box),(P15L4162S11O0.localLedger,P15L4162S11O0.packet,P15L4162S11O0.box),(P15L4162S12O0.localLedger,P15L4162S12O0.packet,P15L4162S12O0.box),(P15L4162S13O0.localLedger,P15L4162S13O0.packet,P15L4162S13O0.box),(P15L4162S14O0.localLedger,P15L4162S14O0.packet,P15L4162S14O0.box),(P15L4162S18O0.localLedger,P15L4162S18O0.packet,P15L4162S18O0.box),(P15L4162S20O0.localLedger,P15L4162S20O0.packet,P15L4162S20O0.box),(P15L4162S21O0.localLedger,P15L4162S21O0.packet,P15L4162S21O0.box),(P15L4162S22O0.localLedger,P15L4162S22O0.packet,P15L4162S22O0.box),(P15L4162S23O0.localLedger,P15L4162S23O0.packet,P15L4162S23O0.box),(P15L4162S24O0.localLedger,P15L4162S24O0.packet,P15L4162S24O0.box),(P15L4162S25O0.localLedger,P15L4162S25O0.packet,P15L4162S25O0.box),(P15L4162S26O0.localLedger,P15L4162S26O0.packet,P15L4162S26O0.box),(P15L4162S27O0.localLedger,P15L4162S27O0.packet,P15L4162S27O0.box),(P15L4162S28O0.localLedger,P15L4162S28O0.packet,P15L4162S28O0.box),(P15L4162S29O0.localLedger,P15L4162S29O0.packet,P15L4162S29O0.box)]
private theorem batchOK_Part0015Block0008 : CropRoute.batchPackets batchRows_Part0015Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P15L4162S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S8O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S11O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S12O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S13O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S14O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S18O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S20O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S21O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S22O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S23O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S24O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S25O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S26O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S27O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S28O0
namespace FifthStrict.CloudRoute.Crop.P15L4162S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0008 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0008 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L4162S29O0

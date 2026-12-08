import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P911L1704S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 911 1704 5 0,.corner [1,72057594037927936,6,0,2,12,1,7,8,0] [0]],[0,1,-7,12315947784109912]⟩
def localLedger : Ledger := fun key => if key = (911,1704,5,0) then some [(0,4716158501352293),(438602740625763297,445676978377791737),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12315947784109912),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L1704S5O0
namespace FifthStrict.CloudRoute.Crop.P911L1734S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 911 1734 0 0,.corner [1,72057594037927936,9,0,2,3,12,1,7,8,10,11,1,5,0] [0]],[0,1,-7,11823530686036685]⟩
def localLedger : Ledger := fun key => if key = (911,1734,0,0) then some [(0,4716158501352293),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(8610882487532388,11823530686036685),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L1734S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(3767261088295419,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 911 2417 0 0,.corner [1,72057594037927936,6,2,0,12,1,7,8,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,16098065707144072]⟩
def localLedger : Ledger := fun key => if key = (911,2417,0,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,16098065707144072),(-2719696793371279,0),(3767261088295419,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,12,1,4,11,0] [0],.corner [1,72057594037927936,5,0,12,1,8,11,0] [6,0,0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.corner [3,68634463625475072,4,0,12,1,4,0,2073539095931392,5,2,12,1,8,11,0,1349591316521472,5,2,12,1,7,8,0] [0],.corner [1,72057594037927936,6,2,0,12,1,7,8,1,4,0] [0],.corner [3,30593178377288704,4,0,12,1,4,0,25316943426078464,5,2,12,1,8,11,0,16147472234560768,5,2,12,1,7,8,0] [0],.corner [1,72057594037927936,7,0,12,1,7,4,8,11,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,0,12,1,7,8,11,1,1,0] [0],.corner [1,72057594037927936,8,0,2,12,1,7,4,8,11,2,3,7,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,1,7,8,11,2,2,5,1,1,1,1,0,0] [0]],[0,1,-4,-19037877553598949,2,2,2,3,-1,1179039625338073,-3,224164908767401200,2,-5,11032693187150872,4,-7,15069044353181679,5,-1,2358079250676146,-9,4036351166030806,2,6,7,-7,15069044353181679,8,9,-7,15069044353181679,-1,2358079250676146,-9,4036351166030806,-4,-19037877553598949,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P911L2417S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,0,12,1,7,8,4,2,0,4,1,1,0,1,0,0] [0],.land 911 2417 2 0,.corner [1,72057594037927936,8,2,0,12,1,7,8,4,11,2,3,7,1,1,7,1,0,0] [0]],[0,1,2,-7,15739365165751087,-4,-21406657466885220]⟩
def localLedger : Ledger := fun key => if key = (911,2417,2,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-21406657466885220,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15739365165751087),(-5439393586742557,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S2O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,12,1,4,8,0] [0],.corner [1,72057594037927936,8,11,0,12,1,7,4,8,10,2,0,4,1,1,0,1,0,0] [0],.land 911 2417 3 0,.corner [1,72057594037927936,6,0,12,1,7,8,11,1,1,0] [0]],[0,1,2,-8,-4907915508093251,3,-7,15275338759728804,-6,-13919310676535071]⟩
def localLedger : Ledger := fun key => if key = (911,2417,3,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13919310676535071,-10878787173485114),(12916323731298582,15275338759728804),(-4907915508093251,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S3O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,0,5,6,12,1,4,2,2,5,1,1,6,1,0,0] [0],.land 911 2417 4 0],[0,1,-7,9181634837236127]⟩
def localLedger : Ledger := fun key => if key = (911,2417,4,0) then some [(0,4716158501352293),(438602740625763297,445676978377791737),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9181634837236127,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S4O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,5,6,12,1,4,8,1,4,0] [0],.land 911 2417 5 0,.corner [1,72057594037927936,5,0,12,1,4,8,0] [0]],[0,1,-7,9294105212314286,2,-4,-16569450634669507]⟩
def localLedger : Ledger := fun key => if key = (911,2417,5,0) then some [(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-21757574346970227,-16569450634669507),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(9294105212314286,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S5O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,12,1,4,8,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,8,0,5,6,12,1,4,8,11,1,4,0] [0],.corner [1,72057594037927936,8,11,0,5,12,1,7,4,8,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,4,0,12,1,4,0] [0],.land 911 2417 7 0,.corner [1,72057594037927936,7,0,12,1,7,4,8,11,1,1,0] [0],.corner [1,72057594037927936,7,0,5,6,12,1,4,8,2,1,5,1,1,6,1,0,0] [6,0,0]],[0,1,2,3,4,-9,3402094098413472,-8,-3747339325271754,5,-7,12257025568889158,-7,10911256325358603,-6,-12603371115208399,3,-5,11588545827847419,6,-4,-14664458256481283]⟩
def localLedger : Ledger := fun key => if key = (911,2417,7,0) then some [(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-16318180760227671,-14664458256481283),(10763603109415485,11588545827847419),(-12603371115208399,-10878787173485114),(10911256325358603,12257025568889158),(-3747339325271754,0),(3402094098413472,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2417S7O0
namespace FifthStrict.CloudRoute.Crop.P911L2429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(3767261088295419,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,12,1,7,8,4,10,2,0,4,1,1,0,1,0,0] [0],.land 911 2429 0 0,.corner [1,72057594037927936,7,0,12,1,7,8,10,11,1,1,0] [0]],[0,1,-8,-4967664223917620,2,-7,14818051900476889]⟩
def localLedger : Ledger := fun key => if key = (911,2429,0,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10878787173485114,-8159090380113836),(12916323731298582,14818051900476889),(-4967664223917620,0),(3767261088295419,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2429S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2429S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,0,12,1,7,8,10,1,1,0] [0],.land 911 2429 1 0,.corner [1,72057594037927936,7,0,12,1,7,8,10,11,1,1,0] [0]],[0,1,-8,-5091769018129143,2,-7,15482831484064779]⟩
def localLedger : Ledger := fun key => if key = (911,2429,1,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,15482831484064779),(-5091769018129143,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2429S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,6,1,9,4,8,11,2,0,3,1,1,6,1,0,0] [0],.land 911 2535 0 0,.corner [1,72057594037927936,8,2,0,6,1,9,4,8,11,2,0,4,1,1,0,1,0,0] [0]],[0,1,-7,10378971922232012,2,-5,10870289421420221]⟩
def localLedger : Ledger := fun key => if key = (911,2535,0,0) then some [(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,10870289421420221),(-21757574346970227,-16318180760227671),(10378971922232012,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2535S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 911 2535 1 0,.corner [1,72057594037927936,6,2,12,1,9,8,11,2,0,3,1,1,12,1,0,0] [2,0,1,0,4,6,8,0,0,0,0]],[0,1,-7,16395394075119012]⟩
def localLedger : Ledger := fun key => if key = (911,2535,1,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16395394075119012),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2535S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(424454265121706416,431528502873734856),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,14939798595664128,7,6,1,9,4,10,11,2,0,57117795442263808,6,6,1,4,10,11,2,0] [6,0,0],.corner [1,72057594037927936,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,2,6,1,9,4,10,11,1,1,0] [6,0,10,0,0]],[0,1,2,-3,221069929750888758,1,-1,2358079250676146,1,2,-3,221069929750888758,1,-1,2358079250676146,-6,-13598483966856393,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P911L2535S2O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 911 2535 3 0,.corner [1,72057594037927936,5,2,6,1,4,11,0] [0]],[0,1,-5,11090983096983944]⟩
def localLedger : Ledger := fun key => if key = (911,2535,3,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,11090983096983944),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P911L2535S3O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(424454265121706416,431528502873734856),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,6,1,8,10,11,2,1,4,1,1,1,1,0,0] [9,0,2,0,1,0,10,8,0,5,0,0,0],.corner [1,72057594037927936,8,2,6,12,1,8,4,10,11,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,6,1,8,11,0] [0],.corner [1,72057594037927936,7,12,1,9,4,10,11,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,6,1,8,10,0] [0]],[0,1,-6,-13598483966856393,2,3,-1,2358079250676146,4,3,-1,2358079250676146,-6,-13598483966856393,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P911L2535S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0911Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P911L1704S5O0.localLedger,P911L1704S5O0.packet,P911L1704S5O0.box),(P911L1734S0O0.localLedger,P911L1734S0O0.packet,P911L1734S0O0.box),(P911L2417S0O0.localLedger,P911L2417S0O0.packet,P911L2417S0O0.box),(P911L2417S1O0.localLedger,P911L2417S1O0.packet,P911L2417S1O0.box),(P911L2417S2O0.localLedger,P911L2417S2O0.packet,P911L2417S2O0.box),(P911L2417S3O0.localLedger,P911L2417S3O0.packet,P911L2417S3O0.box),(P911L2417S4O0.localLedger,P911L2417S4O0.packet,P911L2417S4O0.box),(P911L2417S5O0.localLedger,P911L2417S5O0.packet,P911L2417S5O0.box),(P911L2417S7O0.localLedger,P911L2417S7O0.packet,P911L2417S7O0.box),(P911L2429S0O0.localLedger,P911L2429S0O0.packet,P911L2429S0O0.box),(P911L2429S1O0.localLedger,P911L2429S1O0.packet,P911L2429S1O0.box),(P911L2535S0O0.localLedger,P911L2535S0O0.packet,P911L2535S0O0.box),(P911L2535S1O0.localLedger,P911L2535S1O0.packet,P911L2535S1O0.box),(P911L2535S2O0.localLedger,P911L2535S2O0.packet,P911L2535S2O0.box),(P911L2535S3O0.localLedger,P911L2535S3O0.packet,P911L2535S3O0.box),(P911L2535S4O0.localLedger,P911L2535S4O0.packet,P911L2535S4O0.box)]
private theorem batchOK_Part0911Block0001 : CropRoute.batchPackets batchRows_Part0911Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P911L1704S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L1704S5O0
namespace FifthStrict.CloudRoute.Crop.P911L1734S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L1734S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S2O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S3O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S4O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S5O0
namespace FifthStrict.CloudRoute.Crop.P911L2417S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2417S7O0
namespace FifthStrict.CloudRoute.Crop.P911L2429S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2429S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2429S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2429S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2535S0O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2535S1O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2535S2O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2535S3O0
namespace FifthStrict.CloudRoute.Crop.P911L2535S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0911Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0911Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P911L2535S4O0

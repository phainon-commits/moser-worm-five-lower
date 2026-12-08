import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2459S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2459 1 0,.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,-5,10686722700608599]⟩
def localLedger : Ledger := fun key => if key = (527,2459,1,0) then some [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10686722700608599),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2459S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2459 3 0,.corner [1,72057594037927936,7,2,7,10,1,11,4,0,2,0,3,1,1,7,1,0,0] [0]],[0,1,-5,10739651885733219]⟩
def localLedger : Ledger := fun key => if key = (527,2459,3,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10739651885733219),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2459S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [7,13616684014290432,7,7,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,17556756507600128,5,2,7,1,5,0,0,13292947718080768,6,1,4,5,0,2,7,2,0,3,1,1,4,1,0,0,8108665719925248,9,2,7,10,1,11,8,4,12,9,2,1,5,1,1,10,1,0,2,2,5,1,1,9,1,0,0,10560279646652416,6,9,7,10,1,11,5,2,1,5,1,1,10,1,0,0,8027463466284800,8,0,2,7,10,1,11,8,4,2,2,6,1,1,10,1,0,0,894796965094144,7,7,1,11,5,12,0,2,2,0,3,1,1,1,1,0,0] [0],.land 527 2459 4 0],[0,1,-7,11216018154734496]⟩
def localLedger : Ledger := fun key => if key = (527,2459,4,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11216018154734496,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2459S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [7,13616684014290432,7,7,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,17556756507600128,5,2,7,1,5,0,0,13292947718080768,6,1,4,5,0,2,7,2,0,3,1,1,4,1,0,0,8108665719925248,9,2,7,10,1,11,8,4,12,9,2,1,5,1,1,10,1,0,2,2,5,1,1,9,1,0,0,10560279646652416,6,9,7,10,1,11,5,2,1,5,1,1,10,1,0,0,8027463466284800,8,0,2,7,10,1,11,8,4,2,2,6,1,1,10,1,0,0,894796965094144,7,7,1,11,5,12,0,2,2,0,3,1,1,1,1,0,0] [0],.land 527 2459 7 0,.corner [7,13616684014290432,7,7,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,17556756507600128,5,2,7,1,5,0,0,13292947718080768,6,1,4,5,0,2,7,2,0,3,1,1,4,1,0,0,8108665719925248,9,2,7,10,1,11,8,4,12,9,2,1,5,1,1,10,1,0,2,2,5,1,1,9,1,0,0,10560279646652416,6,9,7,10,1,11,5,2,1,5,1,1,10,1,0,0,8027463466284800,8,0,2,7,10,1,11,8,4,2,2,6,1,1,10,1,0,0,894796965094144,7,7,1,11,5,12,0,2,2,0,3,1,1,1,1,0,0] [6,0,4,12,1,8,0,0,0,0,0]],[0,1,-7,11263659753608613,2,-5,10191893834862923]⟩
def localLedger : Ledger := fun key => if key = (527,2459,7,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10191893834862923),(-13598483966856393,-12238635570170754),(11263659753608613,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2459S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [7,13616684014290432,7,7,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0,17556756507600128,5,2,7,1,5,0,0,13292947718080768,6,1,4,5,0,2,7,2,0,3,1,1,4,1,0,0,8108665719925248,9,2,7,10,1,11,8,4,12,9,2,1,5,1,1,10,1,0,2,2,5,1,1,9,1,0,0,10560279646652416,6,9,7,10,1,11,5,2,1,5,1,1,10,1,0,0,8027463466284800,8,0,2,7,10,1,11,8,4,2,2,6,1,1,10,1,0,0,894796965094144,7,7,1,11,5,12,0,2,2,0,3,1,1,1,1,0,0] [0],.land 527 2459 8 0,.corner [1,72057594037927936,6,2,7,1,11,4,0,1,1,0] [0]],[0,1,-7,11106777401021117,2,-5,10161051743462810]⟩
def localLedger : Ledger := fun key => if key = (527,2459,8,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(8610882487532388,10161051743462810),(-12238635570170754,-10878787173485114),(11106777401021117,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2459S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,9,7,10,1,8,4,2,0,3,1,1,9,1,0,0] [0],.land 527 2467 3 0],[0,1,-7,12996710462631354]⟩
def localLedger : Ledger := fun key => if key = (527,2467,3,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12996710462631354,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2467S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52819039036831488,5,2,7,1,8,4,0,19238555001096448,6,2,9,1,11,8,4,0] [0],.corner [2,44268108914872576,5,2,7,1,8,4,0,27789485123055360,5,2,7,1,8,5,0] [0],.corner [1,72057594037927936,5,0,9,1,11,4,0] [0],.corner [1,72057594037927936,6,2,9,1,11,8,4,0] [0]],[0,1,2,-4,-18697915454427540,-1,3537118876014219,3,-3,12379916066049770]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2467S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,9,7,1,11,4,2,2,5,1,1,1,1,0,0] [0],.land 527 2467 8 0],[0,1,-7,13290657888294035]⟩
def localLedger : Ledger := fun key => if key = (527,2467,8,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(13290657888294035,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2467S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,51701496676983040,5,2,7,1,8,5,0,20356097360944896,6,4,0,9,7,1,11,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2467S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52538884713771008,5,2,7,1,8,5,0,19518709324156928,5,0,7,1,11,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2467S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52538884713771008,5,2,7,1,8,5,0,19518709324156928,5,0,7,1,11,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2467S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0] [8,4,1,5,0,0,0,0,0],.land 527 2472 0 0],[0,1,-7,11605854061935329]⟩
def localLedger : Ledger := fun key => if key = (527,2472,0,0) then some [(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11605854061935329,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2472S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0] [8,1,4,5,0,0,0,0,0],.land 527 2472 1 0],[0,1,-7,11409060449162105]⟩
def localLedger : Ledger := fun key => if key = (527,2472,1,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11409060449162105,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2472S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0] [8,1,4,5,0,0,0,0,0],.land 527 2472 2 0],[0,1,-7,11403150285299114]⟩
def localLedger : Ledger := fun key => if key = (527,2472,2,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11403150285299114,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2472S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2474S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,7,10,1,4,5,0,2,1,4,1,1,10,1,0,0] [0],.land 527 2474 0 0],[0,1,-9,2604822216668043]⟩
def localLedger : Ledger := fun key => if key = (527,2474,0,0) then some [(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2604822216668043,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2474S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2474S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,0,3,1,1,7,1,0,0] [0],.land 527 2474 1 0],[0,1,2,-9,460225367936782,-7,12255088660761417,0,-5,10573819259390272]⟩
def localLedger : Ledger := fun key => if key = (527,2474,1,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10573819259390272),(-12238635570170754,-11558711371827934),(12255088660761417,12916323731298582),(-5439393586742557,-4079545190056918),(460225367936782,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2474S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0028 : List (Ledger × CropRoute.Packet × Box) := [(P527L2459S1O0.localLedger,P527L2459S1O0.packet,P527L2459S1O0.box),(P527L2459S3O0.localLedger,P527L2459S3O0.packet,P527L2459S3O0.box),(P527L2459S4O0.localLedger,P527L2459S4O0.packet,P527L2459S4O0.box),(P527L2459S7O0.localLedger,P527L2459S7O0.packet,P527L2459S7O0.box),(P527L2459S8O0.localLedger,P527L2459S8O0.packet,P527L2459S8O0.box),(P527L2467S3O0.localLedger,P527L2467S3O0.packet,P527L2467S3O0.box),(P527L2467S5O0.localLedger,P527L2467S5O0.packet,P527L2467S5O0.box),(P527L2467S8O0.localLedger,P527L2467S8O0.packet,P527L2467S8O0.box),(P527L2467S11O0.localLedger,P527L2467S11O0.packet,P527L2467S11O0.box),(P527L2467S17O0.localLedger,P527L2467S17O0.packet,P527L2467S17O0.box),(P527L2467S18O0.localLedger,P527L2467S18O0.packet,P527L2467S18O0.box),(P527L2472S0O0.localLedger,P527L2472S0O0.packet,P527L2472S0O0.box),(P527L2472S1O0.localLedger,P527L2472S1O0.packet,P527L2472S1O0.box),(P527L2472S2O0.localLedger,P527L2472S2O0.packet,P527L2472S2O0.box),(P527L2474S0O0.localLedger,P527L2474S0O0.packet,P527L2474S0O0.box),(P527L2474S1O0.localLedger,P527L2474S1O0.packet,P527L2474S1O0.box)]
private theorem batchOK_Part0527Block0028 : CropRoute.batchPackets batchRows_Part0527Block0028 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2459S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2459S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2459S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2459S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2459S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2459S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2459S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S17O0
namespace FifthStrict.CloudRoute.Crop.P527L2467S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2467S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2472S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2472S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2472S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2472S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2474S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2474S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2474S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0028 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0028 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2474S1O0

import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L3601S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,7,8,4,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,1,7,8,4,0] [0],.land 783 3601 4 0],[0,1,0,0,0,0,2,0,-5,9435216679582671,-4,-20993070025609599,-3,10169216768540882,2,-6,-14958332363542032,0,-1,12379916066049769,-3,9727076909039105,0,-1,12969435878718806,-3,8842797190035550,3,-2,436834181187756186,-2,435065621749749076,0,0,4,-9,1448047071932048,0,-7,13720980795856959,-7,13140778092695145,0,-6,-15253287694801317,-5,10259550871632954,-4,-21588414100934609]⟩
def localLedger : Ledger := fun key => if key = (783,3601,4,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21588414100934609,-20397725950284588),(10259550871632954,10763603109415485),(-16318180760227671,-15253287694801317),(13140778092695145,13720980795856959),(-6799241983428197,-5439393586742557),(1448047071932048,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,6,1,11,4,2,0,3,1,1,2,1,0,0] [0],.land 783 3601 6 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,-7,9417777660961582,2,-5,9377073046665498]⟩
def localLedger : Ledger := fun key => if key = (783,3601,6,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9377073046665498),(-19037877553598949,-16318180760227671),(9417777660961582,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3601 9 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,-5,10674616304234287]⟩
def localLedger : Ledger := fun key => if key = (783,3601,9,0) then some [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10674616304234287),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S9O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3601 11 0,.corner [1,72057594037927936,7,9,2,10,1,7,8,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,14797252475957841]⟩
def localLedger : Ledger := fun key => if key = (783,3601,11,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,14797252475957841),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S11O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3601 12 0,.corner [1,72057594037927936,6,9,2,10,1,7,8,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,14854257238601246]⟩
def localLedger : Ledger := fun key => if key = (783,3601,12,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,14854257238601246),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S12O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,4,0] [0],.land 783 3601 13 0,.corner [1,72057594037927936,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-7,14004109494350785,2,-6,-14153380403280054,-5,9881760111851502]⟩
def localLedger : Ledger := fun key => if key = (783,3601,13,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9881760111851502,10763603109415485),(-16318180760227671,-14153380403280054),(12916323731298582,14004109494350785),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3601S13O0
namespace FifthStrict.CloudRoute.Crop.P783L3605S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10225422953944710),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,6,10,1,4,8,2,2,5,1,1,10,1,0,0] [0],.land 783 3605 1 0],[0,1,-7,11557708780478887]⟩
def localLedger : Ledger := fun key => if key = (783,3605,1,0) then some [(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10225422953944710),(-19037877553598949,-17678029156913310),(11557708780478887,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3605S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,10,1,4,12,2,0,3,1,1,6,1,0,0] [0],.land 783 3625 0 0],[0,1,-7,10904637114770279]⟩
def localLedger : Ledger := fun key => if key = (783,3625,0,0) then some [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(10904637114770279,12916323731298582),(-6799241983428197,-5439393586742557),(807270233206161,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3625S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,10,1,4,8,2,0,3,1,1,6,1,0,0] [0],.land 783 3625 1 0],[0,1,-7,11324978604407068]⟩
def localLedger : Ledger := fun key => if key = (783,3625,1,0) then some [(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(11324978604407068,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3625S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,10,1,4,8,1,3,0] [0],.land 783 3625 2 0],[0,1,-7,11251299714503287]⟩
def localLedger : Ledger := fun key => if key = (783,3625,2,0) then some [(9432317002704587,11790396253380733),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(11251299714503287,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3625S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3686 0 0,.corner [1,72057594037927936,5,9,10,1,7,8,0] [0]],[0,1,-7,14543586686514242]⟩
def localLedger : Ledger := fun key => if key = (783,3686,0,0) then some [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,14543586686514242),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3686S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3686 1 0,.corner [1,72057594037927936,4,9,10,1,8,0] [0]],[0,1,-7,14261214592757814]⟩
def localLedger : Ledger := fun key => if key = (783,3686,1,0) then some [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,14261214592757814),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3686S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,6,10,1,4,2,2,5,1,1,10,1,0,0] [0],.land 783 3686 2 0,.corner [1,72057594037927936,5,9,6,10,1,4,0] [6,0,10,0,0]],[0,1,-7,11624658211675466,2,-5,11330470113648700]⟩
def localLedger : Ledger := fun key => if key = (783,3686,2,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11330470113648700),(-16318180760227671,-13598483966856393),(11624658211675466,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3686S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,10,1,4,8,2,1,4,1,1,10,1,0,0] [0],.land 783 3686 4 0],[0,1,-7,11450157056769757]⟩
def localLedger : Ledger := fun key => if key = (783,3686,4,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(11450157056769757,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3686S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,10,1,4,8,1,4,0] [0],.land 783 3686 6 0],[0,1,-7,11057882000010740]⟩
def localLedger : Ledger := fun key => if key = (783,3686,6,0) then some [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(11057882000010740,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3686S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3701S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,11301783264886259),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-5779355685913967,-5439393586742557),(1614540466412322,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 783 3701 0 0,.corner [1,72057594037927936,6,9,2,10,1,7,8,1,4,0] [0]],[0,1,-7,13871959469764927]⟩
def localLedger : Ledger := fun key => if key = (783,3701,0,0) then some [(11790396253380733,14148475504056880),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,11301783264886259),(-17678029156913310,-16318180760227671),(12916323731298582,13871959469764927),(-5779355685913967,-5439393586742557),(1614540466412322,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3701S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0031 : List (Ledger × CropRoute.Packet × Box) := [(P783L3601S4O0.localLedger,P783L3601S4O0.packet,P783L3601S4O0.box),(P783L3601S6O0.localLedger,P783L3601S6O0.packet,P783L3601S6O0.box),(P783L3601S9O0.localLedger,P783L3601S9O0.packet,P783L3601S9O0.box),(P783L3601S11O0.localLedger,P783L3601S11O0.packet,P783L3601S11O0.box),(P783L3601S12O0.localLedger,P783L3601S12O0.packet,P783L3601S12O0.box),(P783L3601S13O0.localLedger,P783L3601S13O0.packet,P783L3601S13O0.box),(P783L3605S1O0.localLedger,P783L3605S1O0.packet,P783L3605S1O0.box),(P783L3625S0O0.localLedger,P783L3625S0O0.packet,P783L3625S0O0.box),(P783L3625S1O0.localLedger,P783L3625S1O0.packet,P783L3625S1O0.box),(P783L3625S2O0.localLedger,P783L3625S2O0.packet,P783L3625S2O0.box),(P783L3686S0O0.localLedger,P783L3686S0O0.packet,P783L3686S0O0.box),(P783L3686S1O0.localLedger,P783L3686S1O0.packet,P783L3686S1O0.box),(P783L3686S2O0.localLedger,P783L3686S2O0.packet,P783L3686S2O0.box),(P783L3686S4O0.localLedger,P783L3686S4O0.packet,P783L3686S4O0.box),(P783L3686S6O0.localLedger,P783L3686S6O0.packet,P783L3686S6O0.box),(P783L3701S0O0.localLedger,P783L3701S0O0.packet,P783L3701S0O0.box)]
private theorem batchOK_Part0783Block0031 : CropRoute.batchPackets batchRows_Part0783Block0031 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L3601S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S9O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S11O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S12O0
namespace FifthStrict.CloudRoute.Crop.P783L3601S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3601S13O0
namespace FifthStrict.CloudRoute.Crop.P783L3605S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3605S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3625S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3625S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3625S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3625S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3686S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3686S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3686S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3686S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3686S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3686S6O0
namespace FifthStrict.CloudRoute.Crop.P783L3701S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0031 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0031 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3701S0O0

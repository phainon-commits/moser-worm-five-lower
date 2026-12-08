import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P781L139S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,3,9,1,4,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,2,9,6,1,7,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,2,9,1,7,8,4,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,9,1,7,8,4,0] [0],.corner [1,72057594037927936,4,9,1,4,2,0] [0],.corner [1,72057594037927936,6,9,1,7,8,4,2,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,4,9,1,7,4,0] [0],.corner [1,72057594037927936,6,2,9,1,7,8,4,2,0,2,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,2,9,1,11,7,8,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-9,-2152720621883098,-8,-8159090380113836,4,-6,-13598483966856393,5,-5,9149062643003162,6,-3,17685594380071100,5,-5,9687242798473936,7,-1,17685594380071100,8,1,2,9,-7,10763603109415485,-9,-2152720621883098,-8,-8159090380113836,4,-6,-13598483966856393,5,-5,9149062643003162,6,-3,17685594380071100,5,-5,9687242798473936,7,-1,17685594380071100,-2,442139859501777517,10,-3,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L139S8O0
namespace FifthStrict.CloudRoute.Crop.P781L139S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,7,8,4,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [3,35784554429067520,4,0,2,1,4,0,5733666294357504,4,9,1,7,4,0,30539373314502912,4,2,9,1,4,0] [0],.corner [1,72057594037927936,6,2,9,1,7,8,4,2,0,2,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,7,4,0] [0],.corner [1,72057594037927936,4,9,1,4,2,0] [0],.corner [1,72057594037927936,6,9,1,7,8,4,2,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,9,1,7,4,2,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,1,7,4,2,0] [10,0,6,12,5,1,0,0,0,0,0],.corner [1,72057594037927936,6,2,9,1,11,7,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,3,-7,10763603109415485,-9,-2152720621883098,-8,-8159090380113836,4,-6,-13598483966856393,5,-5,9149062643003162,6,-3,17685594380071100,7,-5,9687242798473936,8,-1,17685594380071100,9,-2,449214097253805957,10,-3,21222713256085320]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L139S9O0
namespace FifthStrict.CloudRoute.Crop.P781L205S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,7,8,0,0] [0],.land 781 205 0 0,.corner [1,72057594037927936,7,9,2,10,1,7,8,0,2,2,5,1,1,1,1,0,0] [0]],[0,1,-9,-6138233353880296,2,-7,6567141050296314]⟩
def localLedger : Ledger := fun key => if key = (781,205,0,0) then some [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(4305441243766194,6567141050296314),(-8159090380113836,-5439393586742557),(-6138233353880296,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L205S0O0
namespace FifthStrict.CloudRoute.Crop.P781L205S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,4,8,0,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.land 781 205 1 0,.corner [1,72057594037927936,6,9,10,1,7,8,0,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,-9,-5197924265665818,3,-7,7042756479167717,-7,4510511391790614,1,-4,-19182917600894280]⟩
def localLedger : Ledger := fun key => if key = (781,205,1,0) then some [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19182917600894280),(1614540466412322,2152720621883097),(-21757574346970227,-19037877553598949),(4510511391790614,7042756479167717),(-8159090380113836,-5439393586742557),(-5197924265665818,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L205S1O0
namespace FifthStrict.CloudRoute.Crop.P781L205S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.land 781 205 2 0,.corner [1,72057594037927936,6,9,10,1,7,8,0,2,0,3,1,1,10,1,0,0] [0],.corner [2,10570779750185216,5,9,1,7,8,0,0,61486814287742720,5,9,10,1,8,0,0] [0],.corner [1,72057594037927936,6,9,10,1,7,8,0,1,3,0] [0]],[0,1,-9,-5292195054217818,2,-7,6650313528214592,3,0,4,-7,6458161865649291,-2,449214097253805957,-4,-19311071311314795]⟩
def localLedger : Ledger := fun key => if key = (781,205,2,0) then some [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19311071311314795),(1076360310941548,1614540466412322),(-21757574346970227,-19037877553598949),(4305441243766194,6650313528214592),(-8159090380113836,-5439393586742557),(-5292195054217818,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L205S2O0
namespace FifthStrict.CloudRoute.Crop.P781L205S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,10570779750185216,5,9,1,7,8,0,0,61486814287742720,5,9,10,1,8,0,0] [0],.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,7,8,0,1,3,0] [0],.corner [1,72057594037927936,6,9,10,1,7,8,0,1,1,0] [0],.land 781 205 3 0,.corner [1,72057594037927936,6,9,10,1,7,8,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,8,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,7,8,0,2,1,5,1,1,10,1,0,0] [0]],[0,1,2,-7,6458161865649291,-2,449214097253805957,3,4,-9,-5358936959543568,5,-7,6243803493753383,-6,-21726055634762097,6,7,-2,449214097253805957,-4,-19543080190870294]⟩
def localLedger : Ledger := fun key => if key = (781,205,3,0) then some [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-21757574346970227,-19543080190870294),(538180155470774,1076360310941548),(-21726055634762097,-19037877553598949),(4305441243766194,6243803493753383),(-8159090380113836,-5439393586742557),(-5358936959543568,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L205S3O0
namespace FifthStrict.CloudRoute.Crop.P781L205S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,10,1,7,8,0,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,8,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,7,4,8,0,2,0,3,1,1,10,1,0,0] [0],.land 781 205 4 0,.corner [1,72057594037927936,6,9,10,1,7,8,0,1,3,0] [0]],[0,1,2,3,-9,-5858757254828252,4,-7,7160836537941729,-6,-21086042246245042,-5,768229068468441]⟩
def localLedger : Ledger := fun key => if key = (781,205,4,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(17685594380071100,21222713256085320),(-19037877553598949,-16318180760227671),(768229068468441,2152720621883097),(-21086042246245042,-16318180760227671),(4305441243766194,7160836537941729),(-8159090380113836,-5439393586742557),(-5858757254828252,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L205S4O0
namespace FifthStrict.CloudRoute.Crop.P781L250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(1614540466412322,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,10,1,8,0] [0],.corner [1,72057594037927936,8,0,2,9,10,1,7,4,8,2,0,4,1,1,2,1,0,0] [0]],[0,1,-2,449214097253805957]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L250S0O0
namespace FifthStrict.CloudRoute.Crop.P781L250S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(1076360310941548,1614540466412322),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,10,1,8,0] [0],.corner [1,72057594037927936,7,0,2,9,10,1,7,8,2,0,3,1,1,2,1,0,0] [6,10,0,0,0]],[0,1,-2,449214097253805957]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L250S1O0
namespace FifthStrict.CloudRoute.Crop.P781L250S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(538180155470774,1076360310941548),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,8,0] [6,12,0,0,0],.corner [1,72057594037927936,6,0,2,10,1,7,8,0] [6,12,0,0,0]],[0,1,-2,449214097253805957]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L250S2O0
namespace FifthStrict.CloudRoute.Crop.P781L250S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 781 250 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,7,8,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,7996444500867216]⟩
def localLedger : Ledger := fun key => if key = (781,250,3,0) then some [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,7996444500867216),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P781L250S3O0
namespace FifthStrict.CloudRoute.Crop.P781L329S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,440371300063770407),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,1,4,8,0] [0],.corner [1,72057594037927936,7,9,6,10,1,4,8,5,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,1,4,8,5,0] [0]],[0,1,0,-7,9149062643003162,-6,-22097536446141637,0,-1,2358079250676146,2,-3,17685594380071100]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L329S0O0
namespace FifthStrict.CloudRoute.Crop.P781L329S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,1,4,8,0] [0],.corner [1,72057594037927936,7,2,9,10,1,4,8,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,2,9,6,1,11,4,8,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,5,9,1,4,8,0] [0],.corner [1,72057594037927936,6,5,9,1,11,4,8,0] [0]],[0,0,1,2,-9,-2152720621883098,0,-1,1179039625338073,0,-2,439487020344766852,0,-1,2358079250676146,0,-7,9149062643003162,-6,-22097536446141637,3,-4,-19037877553598949,0,-2,440371300063770407,-6,-22437498545313047,4,-3,17685594380071100,0,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L329S1O0
namespace FifthStrict.CloudRoute.Crop.P781L697S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,11,4,8,2,0,3,1,1,9,1,0,0] [12,6,0,9,10,0,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P781L697S0O0
namespace FifthStrict.CloudRoute.Crop.P781L697S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,11,4,8,2,0,3,1,1,9,1,0,0] [0],.land 781 697 1 0],[0,1,-7,5477236793979395]⟩
def localLedger : Ledger := fun key => if key = (781,697,1,0) then some [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(5477236793979395,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L697S1O0
namespace FifthStrict.CloudRoute.Crop.P781L822S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,2,1,8,0] [0],.land 781 822 0 0],[0,1,-5,437434271518526]⟩
def localLedger : Ledger := fun key => if key = (781,822,0,0) then some [(56593902016227524,66026219018932111),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(437434271518526,8610882487532388),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P781L822S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0781Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P781L139S8O0.localLedger,P781L139S8O0.packet,P781L139S8O0.box),(P781L139S9O0.localLedger,P781L139S9O0.packet,P781L139S9O0.box),(P781L205S0O0.localLedger,P781L205S0O0.packet,P781L205S0O0.box),(P781L205S1O0.localLedger,P781L205S1O0.packet,P781L205S1O0.box),(P781L205S2O0.localLedger,P781L205S2O0.packet,P781L205S2O0.box),(P781L205S3O0.localLedger,P781L205S3O0.packet,P781L205S3O0.box),(P781L205S4O0.localLedger,P781L205S4O0.packet,P781L205S4O0.box),(P781L250S0O0.localLedger,P781L250S0O0.packet,P781L250S0O0.box),(P781L250S1O0.localLedger,P781L250S1O0.packet,P781L250S1O0.box),(P781L250S2O0.localLedger,P781L250S2O0.packet,P781L250S2O0.box),(P781L250S3O0.localLedger,P781L250S3O0.packet,P781L250S3O0.box),(P781L329S0O0.localLedger,P781L329S0O0.packet,P781L329S0O0.box),(P781L329S1O0.localLedger,P781L329S1O0.packet,P781L329S1O0.box),(P781L697S0O0.localLedger,P781L697S0O0.packet,P781L697S0O0.box),(P781L697S1O0.localLedger,P781L697S1O0.packet,P781L697S1O0.box),(P781L822S0O0.localLedger,P781L822S0O0.packet,P781L822S0O0.box)]
private theorem batchOK_Part0781Block0002 : CropRoute.batchPackets batchRows_Part0781Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P781L139S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S8O0
namespace FifthStrict.CloudRoute.Crop.P781L139S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L139S9O0
namespace FifthStrict.CloudRoute.Crop.P781L205S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L205S0O0
namespace FifthStrict.CloudRoute.Crop.P781L205S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L205S1O0
namespace FifthStrict.CloudRoute.Crop.P781L205S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L205S2O0
namespace FifthStrict.CloudRoute.Crop.P781L205S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L205S3O0
namespace FifthStrict.CloudRoute.Crop.P781L205S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L205S4O0
namespace FifthStrict.CloudRoute.Crop.P781L250S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L250S0O0
namespace FifthStrict.CloudRoute.Crop.P781L250S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L250S1O0
namespace FifthStrict.CloudRoute.Crop.P781L250S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L250S2O0
namespace FifthStrict.CloudRoute.Crop.P781L250S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L250S3O0
namespace FifthStrict.CloudRoute.Crop.P781L329S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L329S0O0
namespace FifthStrict.CloudRoute.Crop.P781L329S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L329S1O0
namespace FifthStrict.CloudRoute.Crop.P781L697S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L697S0O0
namespace FifthStrict.CloudRoute.Crop.P781L697S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L697S1O0
namespace FifthStrict.CloudRoute.Crop.P781L822S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0781Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0781Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P781L822S0O0

import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L1980S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 783 1980 3 0,.corner [3,54761252733490688,4,2,1,4,8,0,16480985315641344,5,2,6,1,4,8,0,815355988795904,5,0,6,1,4,8,0] [0]],[0,1,-5,12310180294283116]⟩
def localLedger : Ledger := fun key => if key = (783,1980,3,0) then some [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12310180294283116),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1980S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1980S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 783 1980 4 0,.corner [1,72057594037927936,6,2,6,1,11,4,8,2,0,3,1,1,6,1,0,0] [0],.corner [3,54761252733490688,4,2,1,4,8,0,16480985315641344,5,2,6,1,4,8,0,815355988795904,5,0,6,1,4,8,0] [0]],[0,1,-9,7521779511661173,2,-5,12112024072406635]⟩
def localLedger : Ledger := fun key => if key = (783,1980,4,0) then some [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12112024072406635),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,7521779511661173)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1980S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1980S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,54234661418546432,4,2,1,4,8,0,17822932619381504,5,0,6,1,4,8,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L1980S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,8,1,2,0] [0],.land 783 2018 0 0],[0,1,-9,2360886364147386]⟩
def localLedger : Ledger := fun key => if key = (783,2018,0,0) then some [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2360886364147386,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S0O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,0,2,2,5,1,1,1,1,0,0] [0],.land 783 2018 1 0],[0,1,2,-9,135507187892085,-5,7412014899239137]⟩
def localLedger : Ledger := fun key => if key = (783,2018,1,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7412014899239137,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(135507187892085,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S1O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.corner [1,72057594037927936,8,2,9,10,1,11,7,8,0,2,2,6,1,1,1,1,0,0] [0],.land 783 2018 2 0,.corner [1,72057594037927936,5,2,1,11,8,0,0] [0]],[0,1,2,3,-9,3208743397483381,-9,199668710775336,-5,7412014899239137]⟩
def localLedger : Ledger := fun key => if key = (783,2018,2,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7412014899239137,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(199668710775336,3208743397483381)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S2O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.land 783 2018 3 0,.corner [1,72057594037927936,5,2,1,11,8,0,0] [0]],[0,1,2,-9,6056275046421556,0,-7,14775642403505866,-5,7626764543870672]⟩
def localLedger : Ledger := fun key => if key = (783,2018,3,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7626764543870672,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,14775642403505866),(-2719696793371279,0),(4305441243766194,6056275046421556)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S3O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.corner [1,72057594037927936,7,0,2,10,1,7,4,8,0] [0],.land 783 2018 4 0],[0,1,2,-9,2270333747447743,-5,7390807628737834]⟩
def localLedger : Ledger := fun key => if key = (783,2018,4,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7390807628737834,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(2270333747447743,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S4O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.corner [1,72057594037927936,8,0,9,10,1,11,7,4,8,0] [0],.land 783 2018 5 0],[0,1,2,-9,17210956335959,-5,7390812672769417]⟩
def localLedger : Ledger := fun key => if key = (783,2018,5,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7390812672769417,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(17210956335959,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,7,8,0] [0],.land 783 2018 6 0,.corner [1,72057594037927936,7,0,2,1,11,4,8,9,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-9,7405022430313697,-5,7390807628737834]⟩
def localLedger : Ledger := fun key => if key = (783,2018,6,0) then some [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7390807628737834,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,7405022430313697)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2018S6O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,26703725501225728,5,0,2,1,7,8,0,45353868536702208,5,0,2,3,1,8,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L2018S7O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 2034 1 0,.corner [1,72057594037927936,5,0,1,4,8,2,0] [0],.corner [1,72057594037927936,4,0,1,4,8,0] [0]],[0,1,-5,11703139740221877,2,-4,-17246665917836463]⟩
def localLedger : Ledger := fun key => if key = (783,2034,1,0) then some [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246665917836463),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2034S1O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,9,10,1,11,7,4,8,2,0,4,1,1,9,1,0,0] [0],.land 783 2034 3 0,.corner [1,72057594037927936,6,2,9,1,11,4,8,2,0,3,1,1,9,1,0,0] [0]],[0,1,-9,1746046296107481,2,-5,12615187119478738]⟩
def localLedger : Ledger := fun key => if key = (783,2034,3,0) then some [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1746046296107481,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2034S3O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,4,8,2,2,2,5,1,1,1,1,0,0] [0],.land 783 2034 5 0,.corner [1,72057594037927936,8,0,9,6,1,11,4,8,2,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,1,4,8,2,0] [0],.corner [1,72057594037927936,5,9,1,11,4,8,0] [0]],[0,1,2,-9,3901501503684319,-9,896334500300950,3,-5,11703139740221877,4,-4,-17246665917836463]⟩
def localLedger : Ledger := fun key => if key = (783,2034,5,0) then some [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-17246665917836463),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(896334500300950,3901501503684319)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2034S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 783 2034 9 0,.corner [1,72057594037927936,7,2,0,6,1,11,4,8,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,2,0,6,1,11,4,8,0] [0]],[0,1,-9,7588777942021698,2,-5,12615187119478738]⟩
def localLedger : Ledger := fun key => if key = (783,2034,9,0) then some [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,7588777942021698)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2034S9O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 783 2034 11 0,.corner [1,72057594037927936,7,0,6,1,11,4,8,9,1,3,0] [0],.corner [1,72057594037927936,8,0,6,1,11,4,8,9,2,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,6,1,11,4,8,9,2,0,3,1,1,6,1,0,0] [0]],[0,1,-9,6588950722283773,2,-5,11703139740221877,3,-4,-17246666638412403]⟩
def localLedger : Ledger := fun key => if key = (783,2034,11,0) then some [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-17246666638412403),(10763603109415485,11703139740221877),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6588950722283773)] else (none)
end FifthStrict.CloudRoute.Crop.P783L2034S11O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0021 : List (Ledger × CropRoute.Packet × Box) := [(P783L1980S3O0.localLedger,P783L1980S3O0.packet,P783L1980S3O0.box),(P783L1980S4O0.localLedger,P783L1980S4O0.packet,P783L1980S4O0.box),(P783L1980S5O0.localLedger,P783L1980S5O0.packet,P783L1980S5O0.box),(P783L2018S0O0.localLedger,P783L2018S0O0.packet,P783L2018S0O0.box),(P783L2018S1O0.localLedger,P783L2018S1O0.packet,P783L2018S1O0.box),(P783L2018S2O0.localLedger,P783L2018S2O0.packet,P783L2018S2O0.box),(P783L2018S3O0.localLedger,P783L2018S3O0.packet,P783L2018S3O0.box),(P783L2018S4O0.localLedger,P783L2018S4O0.packet,P783L2018S4O0.box),(P783L2018S5O0.localLedger,P783L2018S5O0.packet,P783L2018S5O0.box),(P783L2018S6O0.localLedger,P783L2018S6O0.packet,P783L2018S6O0.box),(P783L2018S7O0.localLedger,P783L2018S7O0.packet,P783L2018S7O0.box),(P783L2034S1O0.localLedger,P783L2034S1O0.packet,P783L2034S1O0.box),(P783L2034S3O0.localLedger,P783L2034S3O0.packet,P783L2034S3O0.box),(P783L2034S5O0.localLedger,P783L2034S5O0.packet,P783L2034S5O0.box),(P783L2034S9O0.localLedger,P783L2034S9O0.packet,P783L2034S9O0.box),(P783L2034S11O0.localLedger,P783L2034S11O0.packet,P783L2034S11O0.box)]
private theorem batchOK_Part0783Block0021 : CropRoute.batchPackets batchRows_Part0783Block0021 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L1980S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1980S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1980S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1980S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1980S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1980S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S0O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S1O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S2O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S3O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S4O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S6O0
namespace FifthStrict.CloudRoute.Crop.P783L2018S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2018S7O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2034S1O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2034S3O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2034S5O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2034S9O0
namespace FifthStrict.CloudRoute.Crop.P783L2034S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0021 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0021 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L2034S11O0

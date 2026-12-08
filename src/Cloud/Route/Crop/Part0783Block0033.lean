import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L3795S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [5,630587589539840,6,9,6,10,1,11,4,2,2,5,1,1,1,1,0,0,33302740342080768,6,9,6,10,1,11,8,2,2,5,1,1,1,1,0,0,3061464957936640,6,9,6,1,11,7,8,2,1,4,1,1,1,1,0,0,6488286930012416,5,9,6,1,7,4,0,28574514218358272,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.land 783 3795 3 0],[0,1,2,0,-7,15485268471895142,0,-6,-15159991124920709,-5,11331864428093333,-4,-20194018951795380]⟩
def localLedger : Ledger := fun key => if key = (783,3795,3,0) then some [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20194018951795380,-19037877553598949),(11331864428093333,11839963420357033),(-16318180760227671,-15159991124920709),(15069044353181679,15485268471895142),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3795S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3806 1 0,.corner [1,72057594037927936,7,9,2,1,11,7,8,5,2,2,6,1,1,11,1,0,0] [0]],[0,1,-7,16765014944888444]⟩
def localLedger : Ledger := fun key => if key = (783,3806,1,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16765014944888444),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3806S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,7,8,0] [0],.land 783 3806 3 0,.corner [1,72057594037927936,6,9,2,1,7,8,4,2,2,5,1,1,7,1,0,0] [0]],[0,1,2,-7,16765061061748628,-5,11521436428792075]⟩
def localLedger : Ledger := fun key => if key = (783,3806,3,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11521436428792075,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16765061061748628),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3806S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,7,8,4,2,1,5,1,1,1,1,0,0] [0],.land 783 3806 12 0],[0,1,-5,11025152720222773]⟩
def localLedger : Ledger := fun key => if key = (783,3806,12,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3806S12O0
namespace FifthStrict.CloudRoute.Crop.P783L3861S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3861 1 0,.corner [1,72057594037927936,6,9,2,1,11,7,8,2,1,5,1,1,1,1,0,0] [0]],[0,1,-7,16427451057554605]⟩
def localLedger : Ledger := fun key => if key = (783,3861,1,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16427451057554605),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3861S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3861S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,11,7,8,12,1,1,0] [0],.land 783 3861 3 0,.corner [1,72057594037927936,8,9,2,1,11,7,8,4,12,2,3,7,1,1,7,1,0,0] [0]],[0,1,2,-7,16206932481944394,-5,10797849922133891]⟩
def localLedger : Ledger := fun key => if key = (783,3861,3,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10797849922133891,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16206932481944394),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3861S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,11,8,0] [0],.land 783 3869 0 0,.corner [1,72057594037927936,6,9,2,1,11,7,8,0] [0]],[0,1,2,-7,13944240442344373,-5,9049667118363185]⟩
def localLedger : Ledger := fun key => if key = (783,3869,0,0) then some [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-17678029156913310,-16318180760227671),(9049667118363185,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,13944240442344373),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3869S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,12,9,2,10,1,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,8,4,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,11,8,12,0] [0],.corner [1,72057594037927936,6,9,2,1,11,8,12,0] [2,0,6,10,4,12,0,0,0,0,0],.corner [2,25834236737909760,6,9,2,1,11,8,12,0,46223357300018176,7,12,9,2,10,1,11,4,0] [0]],[0,1,-3,8842797190035550,0,2,-3,8842797190035550,-2,426222824559713526,0,3,-3,8842797190035550,0,4,-3,8842797190035550,-2,429759943435727746,-2,427991383997720636]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3869S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 783 3869 4 0,.corner [2,21394908489435392,6,2,1,7,8,12,9,0,50662685548492544,6,2,1,11,8,12,9,0] [0]],[0,1,-7,13979346902159651]⟩
def localLedger : Ledger := fun key => if key = (783,3869,4,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,13979346902159651),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3869S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,7,8,4,12,2,0,3,1,1,2,1,0,0] [0],.land 783 3869 5 0],[0,1,0,-7,13981543938201868,-5,9340498053083725]⟩
def localLedger : Ledger := fun key => if key = (783,3869,5,0) then some [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9340498053083725,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,13981543938201868),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3869S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 783 3869 7 0,.corner [1,72057594037927936,6,9,2,1,7,8,12,1,1,0] [0]],[0,1,-7,14690092745560277]⟩
def localLedger : Ledger := fun key => if key = (783,3869,7,0) then some [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14690092745560277),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3869S7O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(12916323731298582,13454503886769356),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,11,4,8,0] [0],.corner [4,48633929989631744,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,10944620991005184,5,9,10,1,11,4,0,3392548801058560,5,9,1,11,4,12,0,9086494256232448,5,9,2,1,11,4,0] [0]],[0,1,-1,11790396253380733,0,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L3883S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3883 1 0,.corner [4,48633929989631744,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,10944620991005184,5,9,10,1,11,4,0,3392548801058560,5,9,1,11,4,12,0,9086494256232448,5,9,2,1,11,4,0] [0]],[0,1,-5,16207278358395776]⟩
def localLedger : Ledger := fun key => if key = (783,3883,1,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16207278358395776),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3883S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3883 2 0,.corner [4,48633929989631744,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,10944620991005184,5,9,10,1,11,4,0,3392548801058560,5,9,1,11,4,12,0,9086494256232448,5,9,2,1,11,4,0] [0]],[0,1,-5,16739146268628828]⟩
def localLedger : Ledger := fun key => if key = (783,3883,2,0) then some [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16739146268628828),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3883S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3883 3 0,.corner [4,48633929989631744,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,10944620991005184,5,9,10,1,11,4,0,3392548801058560,5,9,1,11,4,12,0,9086494256232448,5,9,2,1,11,4,0] [0]],[0,1,-5,15235341030430231]⟩
def localLedger : Ledger := fun key => if key = (783,3883,3,0) then some [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,15235341030430231),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3883S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 3883 4 0,.corner [1,72057594037927936,5,9,1,7,4,8,0] [0],.corner [4,48633929989631744,6,12,0,10,1,11,4,2,1,4,1,1,10,1,0,0,10944620991005184,5,9,10,1,11,4,0,3392548801058560,5,9,1,11,4,12,0,9086494256232448,5,9,2,1,11,4,0] [0]],[0,1,-7,15730492714197197,2,-5,14394900885248561]⟩
def localLedger : Ledger := fun key => if key = (783,3883,4,0) then some [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,14394900885248561),(-19037877553598949,-16318180760227671),(12916323731298582,15730492714197197),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L3883S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0033 : List (Ledger × CropRoute.Packet × Box) := [(P783L3795S3O0.localLedger,P783L3795S3O0.packet,P783L3795S3O0.box),(P783L3806S1O0.localLedger,P783L3806S1O0.packet,P783L3806S1O0.box),(P783L3806S3O0.localLedger,P783L3806S3O0.packet,P783L3806S3O0.box),(P783L3806S12O0.localLedger,P783L3806S12O0.packet,P783L3806S12O0.box),(P783L3861S1O0.localLedger,P783L3861S1O0.packet,P783L3861S1O0.box),(P783L3861S3O0.localLedger,P783L3861S3O0.packet,P783L3861S3O0.box),(P783L3869S0O0.localLedger,P783L3869S0O0.packet,P783L3869S0O0.box),(P783L3869S3O0.localLedger,P783L3869S3O0.packet,P783L3869S3O0.box),(P783L3869S4O0.localLedger,P783L3869S4O0.packet,P783L3869S4O0.box),(P783L3869S5O0.localLedger,P783L3869S5O0.packet,P783L3869S5O0.box),(P783L3869S7O0.localLedger,P783L3869S7O0.packet,P783L3869S7O0.box),(P783L3883S0O0.localLedger,P783L3883S0O0.packet,P783L3883S0O0.box),(P783L3883S1O0.localLedger,P783L3883S1O0.packet,P783L3883S1O0.box),(P783L3883S2O0.localLedger,P783L3883S2O0.packet,P783L3883S2O0.box),(P783L3883S3O0.localLedger,P783L3883S3O0.packet,P783L3883S3O0.box),(P783L3883S4O0.localLedger,P783L3883S4O0.packet,P783L3883S4O0.box)]
private theorem batchOK_Part0783Block0033 : CropRoute.batchPackets batchRows_Part0783Block0033 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L3795S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3795S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3806S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3806S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3806S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3806S12O0
namespace FifthStrict.CloudRoute.Crop.P783L3861S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3861S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3861S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3861S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3869S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3869S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3869S4O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3869S5O0
namespace FifthStrict.CloudRoute.Crop.P783L3869S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3869S7O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3883S0O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3883S1O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3883S2O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3883S3O0
namespace FifthStrict.CloudRoute.Crop.P783L3883S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0033 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0033 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L3883S4O0

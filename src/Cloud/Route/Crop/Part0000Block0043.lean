import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L11834S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,10,1,3,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,4,0,9,5,10,1,3,1,4,0] [0],.land 0 11834 1 0],[0,1,2,-9,-4082381196814266,-7,-14260965994058383]⟩
def localLedger : Ledger := fun key => if key = (0,11834,1,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14260965994058383,-12916323731298583),(-2719696793371279,-1359848396685640),(-4082381196814266,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,29100739815370240,6,10,1,3,4,0,5,0,42956854222557696,5,4,0,5,1,7,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11834S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,5,6,1,11,12,1,3,0] [0],.land 0 11834 3 0,.corner [1,72057594037927936,7,4,0,5,6,1,11,12,1,5,0] [0]],[0,1,2,-9,-265625188326073,-7,-14454902523228003]⟩
def localLedger : Ledger := fun key => if key = (0,11834,3,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14454902523228003,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-265625188326073)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,43142200581118976,5,4,0,5,1,7,0,11850281278537728,6,5,1,11,3,4,9,0,17065112178271232,6,9,5,6,1,3,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11834S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,5,6,1,11,3,2,0,3,1,1,9,1,0,0] [0],.land 0 11834 5 0],[0,1,-7,-13957057326595899]⟩
def localLedger : Ledger := fun key => if key = (0,11834,5,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13957057326595899,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S5O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,70353273240186880,5,4,0,5,1,7,0,1704320797741056,5,4,5,6,1,7,0] [0],.corner [1,72057594037927936,6,4,9,5,1,11,3,1,1,0] [0],.corner [1,72057594037927936,6,4,9,5,6,1,11,0] [0]],[0,1,-1,74279496396298625,2,-3,12379916066049770]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L11834S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,9,5,6,1,11,1,6,0] [0],.land 0 11834 7 0,.corner [1,72057594037927936,8,4,0,9,5,6,1,11,12,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,-9,-937653765874179,-7,-14020814606376598]⟩
def localLedger : Ledger := fun key => if key = (0,11834,7,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14020814606376598,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-937653765874179)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S7O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,4,0,9,5,6,10,1,11,3,2,0,4,1,1,0,1,0,2,0,3,1,1,10,1,0,0] [0],.land 0 11834 8 0],[0,1,-7,-14456711889414295]⟩
def localLedger : Ledger := fun key => if key = (0,11834,8,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14456711889414295,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S8O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,9,5,6,1,11,1,4,0] [0],.land 0 11834 9 0,.corner [1,72057594037927936,7,4,0,9,5,6,1,11,1,6,0] [0]],[0,1,2,-9,-2498380900483037,-7,-14421836734475879]⟩
def localLedger : Ledger := fun key => if key = (0,11834,9,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-14421836734475879,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2498380900483037)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S9O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,11,1,5,0] [0],.land 0 11834 10 0],[0,1,0,-9,-973135645754395,-7,-13930450780573335]⟩
def localLedger : Ledger := fun key => if key = (0,11834,10,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13930450780573335,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-973135645754395)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S10O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,6,1,11,1,5,0] [0],.land 0 11834 11 0],[0,1,0,-9,-1012715441007548,-7,-13755354429940872]⟩
def localLedger : Ledger := fun key => if key = (0,11834,11,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-13755354429940872,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1012715441007548)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11834S11O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,5,6,10,1,3,1,6,0] [0],.land 0 11836 0 0],[0,1,-7,-14108801252152551]⟩
def localLedger : Ledger := fun key => if key = (0,11836,0,0) then some [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14108801252152551,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11836S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,9,5,6,1,12,2,3,6,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,9,5,6,1,12,4,0] [0],.land 0 11836 1 0,.corner [1,72057594037927936,6,4,0,5,10,1,12,2,0,3,1,1,0,1,0,0] [0]],[0,1,2,0,-9,-1586293889549455,3,-8,-2738695858903288,-8,-5137360578452880,-7,-13432439130899003]⟩
def localLedger : Ledger := fun key => if key = (0,11836,1,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-13432439130899003,-12916323731298583),(-5137360578452880,-2738695858903288),(-2152720621883098,-1586293889549455)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11836S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,9,5,6,1,11,12,2,2,5,1,1,6,1,0,0] [0],.land 0 11836 2 0,.corner [1,72057594037927936,8,4,0,9,5,6,1,11,12,1,6,0] [0]],[0,1,2,-9,-198727638597201,-7,-14473439339294260]⟩
def localLedger : Ledger := fun key => if key = (0,11836,2,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14473439339294260,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-198727638597201)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11836S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,5,10,1,3,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,4,0,5,10,1,3,1,3,0] [0],.land 0 11836 3 0],[0,1,2,-9,-4177050463861295,-7,-14327613503935944]⟩
def localLedger : Ledger := fun key => if key = (0,11836,3,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14327613503935944,-12916323731298583),(-2719696793371279,0),(-4177050463861295,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11836S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,5,6,1,11,12,1,3,0] [0],.land 0 11836 4 0,.corner [1,72057594037927936,7,4,0,5,6,1,11,12,1,5,0] [0]],[0,1,2,-9,-265625188326073,-7,-14471629973107968]⟩
def localLedger : Ledger := fun key => if key = (0,11836,4,0) then some [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-14471629973107968,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-265625188326073)] else (none)
end FifthStrict.CloudRoute.Crop.P0L11836S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0043 : List (Ledger × CropRoute.Packet × Box) := [(P0L11834S1O0.localLedger,P0L11834S1O0.packet,P0L11834S1O0.box),(P0L11834S2O0.localLedger,P0L11834S2O0.packet,P0L11834S2O0.box),(P0L11834S3O0.localLedger,P0L11834S3O0.packet,P0L11834S3O0.box),(P0L11834S4O0.localLedger,P0L11834S4O0.packet,P0L11834S4O0.box),(P0L11834S5O0.localLedger,P0L11834S5O0.packet,P0L11834S5O0.box),(P0L11834S6O0.localLedger,P0L11834S6O0.packet,P0L11834S6O0.box),(P0L11834S7O0.localLedger,P0L11834S7O0.packet,P0L11834S7O0.box),(P0L11834S8O0.localLedger,P0L11834S8O0.packet,P0L11834S8O0.box),(P0L11834S9O0.localLedger,P0L11834S9O0.packet,P0L11834S9O0.box),(P0L11834S10O0.localLedger,P0L11834S10O0.packet,P0L11834S10O0.box),(P0L11834S11O0.localLedger,P0L11834S11O0.packet,P0L11834S11O0.box),(P0L11836S0O0.localLedger,P0L11836S0O0.packet,P0L11836S0O0.box),(P0L11836S1O0.localLedger,P0L11836S1O0.packet,P0L11836S1O0.box),(P0L11836S2O0.localLedger,P0L11836S2O0.packet,P0L11836S2O0.box),(P0L11836S3O0.localLedger,P0L11836S3O0.packet,P0L11836S3O0.box),(P0L11836S4O0.localLedger,P0L11836S4O0.packet,P0L11836S4O0.box)]
private theorem batchOK_Part0000Block0043 : CropRoute.batchPackets batchRows_Part0000Block0043 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L11834S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S4O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S5O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S6O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S7O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S8O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S9O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S10O0
namespace FifthStrict.CloudRoute.Crop.P0L11834S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11834S11O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11836S0O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11836S1O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11836S2O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11836S3O0
namespace FifthStrict.CloudRoute.Crop.P0L11836S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0043 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0043 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L11836S4O0

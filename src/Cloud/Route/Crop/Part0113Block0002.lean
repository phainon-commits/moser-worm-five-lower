import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P113L89S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,10,1,3,7,4,1,1,0] [0],.land 113 89 0 0],[0,1,-9,-6209212245735476]⟩
def localLedger : Ledger := fun key => if key = (113,89,0,0) then some [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-6209212245735476,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L89S0O0
namespace FifthStrict.CloudRoute.Crop.P113L89S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,10,11,1,3,4,1,1,0] [0],.land 113 89 1 0],[0,1,-9,-8535210484577518]⟩
def localLedger : Ledger := fun key => if key = (113,89,1,0) then some [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-8535210484577518,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L89S1O0
namespace FifthStrict.CloudRoute.Crop.P113L135S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,11,4,12,1,3,0] [0],.land 113 135 3 0,.corner [1,72057594037927936,6,0,5,10,11,4,12,1,1,0] [0]],[0,1,2,-8,8158641101015009,-7,-13651677963639101]⟩
def localLedger : Ledger := fun key => if key = (113,135,3,0) then some [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13651677963639101,-12916323731298583),(5439393586742556,8158641101015009),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L135S3O0
namespace FifthStrict.CloudRoute.Crop.P113L151S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.corner [1,72057594037927936,8,0,9,2,5,10,11,1,7,1,7,0] [0],.land 113 151 0 0],[0,0,1,2,-9,-8085945797269845,0,-6,14724081592092027,-5,-10733557975005432,-4,12468238626805310]⟩
def localLedger : Ledger := fun key => if key = (113,151,0,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(12468238626805310,16318180760227669),(-10733557975005432,-8610882487532389),(10878787173485113,14724081592092027),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8085945797269845,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S0O0
namespace FifthStrict.CloudRoute.Crop.P113L151S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 151 1 0],[0,0,1,0,-6,15688114201991611,-5,-11266802905860548,-4,11504462541940501]⟩
def localLedger : Ledger := fun key => if key = (113,151,1,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(11504462541940501,16318180760227669),(-11266802905860548,-8610882487532389),(10878787173485113,15688114201991611),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S1O0
namespace FifthStrict.CloudRoute.Crop.P113L151S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 151 2 0],[0,1,-5,-11773730962221133]⟩
def localLedger : Ledger := fun key => if key = (113,151,2,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-11773730962221133,-8610882487532389),(10878787173485113,16318180760227669),(-14530864197710906,-13992684042240132),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S2O0
namespace FifthStrict.CloudRoute.Crop.P113L151S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.land 113 151 3 0],[0,1,-5,-12254364481941337]⟩
def localLedger : Ledger := fun key => if key = (113,151,3,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12254364481941337,-8610882487532389),(10878787173485113,16318180760227669),(-15069044353181680,-14530864197710906),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S3O0
namespace FifthStrict.CloudRoute.Crop.P113L151S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,3,11,7,12,2,1,4,1,1,3,1,0,0] [0],.land 113 151 10 0],[0,1,-5,-16147502260685673]⟩
def localLedger : Ledger := fun key => if key = (113,151,10,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-16147502260685673,-12916323731298583),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S10O0
namespace FifthStrict.CloudRoute.Crop.P113L151S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,10,11,1,7,2,0,4,1,1,9,1,0,0] [0],.land 113 151 12 0],[0,1,-5,-12870353148030206]⟩
def localLedger : Ledger := fun key => if key = (113,151,12,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12870353148030206,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S12O0
namespace FifthStrict.CloudRoute.Crop.P113L151S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,3,11,7,12,2,1,5,1,1,5,1,0,0] [0],.land 113 151 13 0],[0,1,-5,-12870353148030206]⟩
def localLedger : Ledger := fun key => if key = (113,151,13,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12870353148030206,-8610882487532389),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P113L151S13O0
namespace FifthStrict.CloudRoute.Crop.P113L153S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(14958332363542030,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [6,32314015329811712,7,7,12,0,9,5,10,1,2,0,4,1,1,12,1,0,0,20423367710378752,8,12,0,9,5,10,1,11,7,2,3,7,1,1,10,1,0,0,12621252968240640,5,0,5,1,7,12,0,3491381715304448,5,0,5,11,7,12,0,2022134619354368,6,0,5,1,3,7,12,2,1,4,1,1,1,1,0,0,1185441694838016,5,0,2,5,3,7,0] [8,0,12,10,6,0,0,0,0],.land 113 153 0 0],[0,1,-5,-11765134491252408]⟩
def localLedger : Ledger := fun key => if key = (113,153,0,0) then some [(66026219018932111,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-11765134491252408,-8610882487532389),(14958332363542030,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P113L153S0O0
namespace FifthStrict.CloudRoute.Crop.P113L155S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,789193038074880,6,7,0,2,5,6,1,0,10614266353647616,5,0,2,5,3,7,0,60654134646205440,5,0,5,6,1,7,0] [0],.land 113 155 1 0],[0,1,-5,-11011599407360180]⟩
def localLedger : Ledger := fun key => if key = (113,155,1,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-11011599407360180,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L155S1O0
namespace FifthStrict.CloudRoute.Crop.P113L155S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,789193038074880,6,7,0,2,5,6,1,0,10614266353647616,5,0,2,5,3,7,0,60654134646205440,5,0,5,6,1,7,0] [0],.land 113 155 2 0],[0,1,-5,-12371883932633734]⟩
def localLedger : Ledger := fun key => if key = (113,155,2,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-12371883932633734,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L155S2O0
namespace FifthStrict.CloudRoute.Crop.P113L155S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,789193038074880,6,7,0,2,5,6,1,0,10614266353647616,5,0,2,5,3,7,0,60654134646205440,5,0,5,6,1,7,0] [0],.land 113 155 3 0],[0,1,-5,-11011599407360180]⟩
def localLedger : Ledger := fun key => if key = (113,155,3,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11011599407360180,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L155S3O0
namespace FifthStrict.CloudRoute.Crop.P113L155S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,789193038074880,6,7,0,2,5,6,1,0,10614266353647616,5,0,2,5,3,7,0,60654134646205440,5,0,5,6,1,7,0] [0],.land 113 155 4 0,.corner [1,72057594037927936,7,0,2,5,6,3,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,5,6,3,11,7,12,2,0,4,1,1,9,1,0,2,0,3,1,1,3,1,0,0] [0]],[0,1,2,-9,-6748914257592,3,-7,-13544132725113433,-5,-10410239874012891]⟩
def localLedger : Ledger := fun key => if key = (113,155,4,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10410239874012891,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-13544132725113433),(2719696793371278,5439393586742556),(-2152720621883098,-6748914257592)] else (none)
end FifthStrict.CloudRoute.Crop.P113L155S4O0
namespace FifthStrict.CloudRoute.Crop.P113L155S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,789193038074880,6,7,0,2,5,6,1,0,10614266353647616,5,0,2,5,3,7,0,60654134646205440,5,0,5,6,1,7,0] [0],.land 113 155 5 0],[0,1,-5,-12371883932633734]⟩
def localLedger : Ledger := fun key => if key = (113,155,5,0) then some [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12371883932633734,-8610882487532389),(16318180760227669,17678029156913308),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P113L155S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0113Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P113L89S0O0.localLedger,P113L89S0O0.packet,P113L89S0O0.box),(P113L89S1O0.localLedger,P113L89S1O0.packet,P113L89S1O0.box),(P113L135S3O0.localLedger,P113L135S3O0.packet,P113L135S3O0.box),(P113L151S0O0.localLedger,P113L151S0O0.packet,P113L151S0O0.box),(P113L151S1O0.localLedger,P113L151S1O0.packet,P113L151S1O0.box),(P113L151S2O0.localLedger,P113L151S2O0.packet,P113L151S2O0.box),(P113L151S3O0.localLedger,P113L151S3O0.packet,P113L151S3O0.box),(P113L151S10O0.localLedger,P113L151S10O0.packet,P113L151S10O0.box),(P113L151S12O0.localLedger,P113L151S12O0.packet,P113L151S12O0.box),(P113L151S13O0.localLedger,P113L151S13O0.packet,P113L151S13O0.box),(P113L153S0O0.localLedger,P113L153S0O0.packet,P113L153S0O0.box),(P113L155S1O0.localLedger,P113L155S1O0.packet,P113L155S1O0.box),(P113L155S2O0.localLedger,P113L155S2O0.packet,P113L155S2O0.box),(P113L155S3O0.localLedger,P113L155S3O0.packet,P113L155S3O0.box),(P113L155S4O0.localLedger,P113L155S4O0.packet,P113L155S4O0.box),(P113L155S5O0.localLedger,P113L155S5O0.packet,P113L155S5O0.box)]
private theorem batchOK_Part0113Block0002 : CropRoute.batchPackets batchRows_Part0113Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P113L89S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L89S0O0
namespace FifthStrict.CloudRoute.Crop.P113L89S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L89S1O0
namespace FifthStrict.CloudRoute.Crop.P113L135S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L135S3O0
namespace FifthStrict.CloudRoute.Crop.P113L151S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S0O0
namespace FifthStrict.CloudRoute.Crop.P113L151S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S1O0
namespace FifthStrict.CloudRoute.Crop.P113L151S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S2O0
namespace FifthStrict.CloudRoute.Crop.P113L151S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S3O0
namespace FifthStrict.CloudRoute.Crop.P113L151S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S10O0
namespace FifthStrict.CloudRoute.Crop.P113L151S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S12O0
namespace FifthStrict.CloudRoute.Crop.P113L151S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L151S13O0
namespace FifthStrict.CloudRoute.Crop.P113L153S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L153S0O0
namespace FifthStrict.CloudRoute.Crop.P113L155S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L155S1O0
namespace FifthStrict.CloudRoute.Crop.P113L155S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L155S2O0
namespace FifthStrict.CloudRoute.Crop.P113L155S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L155S3O0
namespace FifthStrict.CloudRoute.Crop.P113L155S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L155S4O0
namespace FifthStrict.CloudRoute.Crop.P113L155S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0113Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0113Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P113L155S5O0

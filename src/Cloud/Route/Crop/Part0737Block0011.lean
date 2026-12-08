import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P737L2512S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 7 0,.corner [1,72057594037927936,7,11,2,12,1,3,5,10,0] [0]],[0,1,-7,-2843916519445292]⟩
def localLedger : Ledger := fun key => if key = (737,2512,7,0) then some [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2843916519445292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S7O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 8 0,.corner [1,72057594037927936,8,0,11,2,12,1,3,5,10,2,2,6,1,1,12,1,0,0] [0]],[0,1,-7,-2844090898822863]⟩
def localLedger : Ledger := fun key => if key = (737,2512,8,0) then some [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2844090898822863),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S8O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 9 0,.corner [1,72057594037927936,7,11,2,12,1,8,5,10,0] [0]],[0,1,-7,-608450721176561]⟩
def localLedger : Ledger := fun key => if key = (737,2512,9,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608450721176561),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S9O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 10 0,.corner [1,72057594037927936,8,0,11,2,12,1,8,5,10,2,2,6,1,1,12,1,0,0] [0]],[0,1,-7,-608625100554133]⟩
def localLedger : Ledger := fun key => if key = (737,2512,10,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608625100554133),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S10O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,2,7,1,3,4,10,2,2,6,1,1,7,1,0,0] [0],.land 737 2512 11 0,.corner [1,72057594037927936,9,11,0,2,7,1,8,3,5,10,2,2,7,1,1,7,1,2,1,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,8,11,0,2,7,1,8,5,10,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,11,0,2,7,1,8,5,10,2,2,6,1,1,7,1,0,0] [6,10,0,0,0]],[0,1,2,-9,-3857771191014580,3,-7,-3238709268539993,-7,-7750006088105622,4,-6,16613987271816530]⟩
def localLedger : Ledger := fun key => if key = (737,2512,11,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,16613987271816530),(-7750006088105622,-3238709268539993),(-10878787173485114,-5439393586742557),(-8610882487532389,-3857771191014580)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S11O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 12 0,.corner [1,72057594037927936,9,0,2,7,1,8,3,5,10,11,2,1,6,1,1,7,1,2,1,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,9,0,2,12,9,1,8,5,10,11,2,1,6,1,1,12,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,7,0,2,7,8,5,10,11,2,1,4,1,1,7,1,0,0] [0]],[0,1,-9,-868965584933465,2,-7,-1725331178973458,3,-6,19962099423656488]⟩
def localLedger : Ledger := fun key => if key = (737,2512,12,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,-868965584933465)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S12O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2512 13 0,.corner [1,72057594037927936,8,0,11,2,7,1,8,5,10,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,7,8,5,4,10,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-1725331178973458,2,-6,19962099423656488]⟩
def localLedger : Ledger := fun key => if key = (737,2512,13,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2512S13O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,12,9,1,3,4,2,0,4,1,1,7,1,0,0] [6,0,10,0,0],.corner [1,72057594037927936,8,0,6,7,12,9,1,3,4,2,1,5,1,1,7,1,0,0] [6,0,10,0,0],.corner [1,72057594037927936,9,0,11,6,7,12,9,1,3,4,2,2,6,1,1,7,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,9,0,11,2,7,12,9,1,3,4,2,2,6,1,1,7,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,9,0,11,6,7,12,9,1,3,4,2,2,6,1,1,7,1,0,2,2,5,1,1,0,1,0,0] [6,0,0]],[0,1,-2,318340698841279812,2,3,-7,-12916323731298583,4,-2,318340698841279812,-3,205152894808824767]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L2543S0O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,6,7,1,3,4,10,2,2,6,1,1,7,1,0,0] [0],.land 737 2543 1 0,.corner [1,72057594037927936,7,11,0,6,7,1,3,10,1,4,0] [0]],[0,1,2,-9,-1406834451597995,-7,-14415989260719701]⟩
def localLedger : Ledger := fun key => if key = (737,2543,1,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-14415989260719701,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S1O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,6,7,9,1,3,4,10,11,2,1,5,1,1,7,1,0,2,2,5,1,1,11,1,0,0] [0],.land 737 2543 2 0,.corner [1,72057594037927936,7,0,6,7,1,3,10,11,1,3,0] [0]],[0,1,2,-9,-1097535155525534,-7,-15509809847272580]⟩
def localLedger : Ledger := fun key => if key = (737,2543,2,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S2O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,1,3,4,10,2,1,4,1,1,7,1,0,0] [0],.land 737 2543 3 0],[0,1,-7,-15573193868716162]⟩
def localLedger : Ledger := fun key => if key = (737,2543,3,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-15573193868716162,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S3O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,2,12,9,1,3,5,1,4,0] [6,10,0,0,0],.corner [1,72057594037927936,7,0,2,12,9,1,3,5,1,3,0] [6,10,0,9,0,0,0],.corner [2,58953158937869824,5,2,1,3,4,0,0,13104435100058112,7,9,1,3,5,0,2,12,0] [6,2,0,0,0]],[0,1,2,-3,205152894808824767,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L2543S4O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 5 0,.corner [1,72057594037927936,7,11,0,2,7,1,3,10,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,10,11,0,2,12,9,1,3,8,5,10,2,2,8,1,1,12,1,2,2,6,1,1,1,1,0,0,0] [0]],[0,1,-9,-1406834451597995,2,-7,-2165972013426672]⟩
def localLedger : Ledger := fun key => if key = (737,2543,5,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S5O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 6 0,.corner [1,72057594037927936,8,0,2,12,9,1,3,10,11,1,5,0] [0],.corner [1,72057594037927936,10,0,2,12,9,1,3,8,5,10,11,2,2,7,1,1,9,1,2,1,5,1,1,1,1,0,0,2,1,4,1,1,11,1,0,0] [0]],[0,1,-9,-1097535155525534,2,-7,-1716100601177199]⟩
def localLedger : Ledger := fun key => if key = (737,2543,6,0) then some [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1716100601177199),(-5439393586742557,0),(-8610882487532389,-1097535155525534)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S6O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 7 0,.corner [1,72057594037927936,6,11,2,1,3,5,10,0] [0]],[0,1,-7,-3886445069410093]⟩
def localLedger : Ledger := fun key => if key = (737,2543,7,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886445069410093),(-10878787173485114,-5439393586742557),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S7O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 2543 8 0,.corner [1,72057594037927936,8,0,11,2,12,1,3,5,10,2,2,6,1,1,12,1,0,0] [0]],[0,1,-7,-3886669168527551]⟩
def localLedger : Ledger := fun key => if key = (737,2543,8,0) then some [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886669168527551),(-5439393586742557,0),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L2543S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0737Block0011 : List (Ledger × CropRoute.Packet × Box) := [(P737L2512S7O0.localLedger,P737L2512S7O0.packet,P737L2512S7O0.box),(P737L2512S8O0.localLedger,P737L2512S8O0.packet,P737L2512S8O0.box),(P737L2512S9O0.localLedger,P737L2512S9O0.packet,P737L2512S9O0.box),(P737L2512S10O0.localLedger,P737L2512S10O0.packet,P737L2512S10O0.box),(P737L2512S11O0.localLedger,P737L2512S11O0.packet,P737L2512S11O0.box),(P737L2512S12O0.localLedger,P737L2512S12O0.packet,P737L2512S12O0.box),(P737L2512S13O0.localLedger,P737L2512S13O0.packet,P737L2512S13O0.box),(P737L2543S0O0.localLedger,P737L2543S0O0.packet,P737L2543S0O0.box),(P737L2543S1O0.localLedger,P737L2543S1O0.packet,P737L2543S1O0.box),(P737L2543S2O0.localLedger,P737L2543S2O0.packet,P737L2543S2O0.box),(P737L2543S3O0.localLedger,P737L2543S3O0.packet,P737L2543S3O0.box),(P737L2543S4O0.localLedger,P737L2543S4O0.packet,P737L2543S4O0.box),(P737L2543S5O0.localLedger,P737L2543S5O0.packet,P737L2543S5O0.box),(P737L2543S6O0.localLedger,P737L2543S6O0.packet,P737L2543S6O0.box),(P737L2543S7O0.localLedger,P737L2543S7O0.packet,P737L2543S7O0.box),(P737L2543S8O0.localLedger,P737L2543S8O0.packet,P737L2543S8O0.box)]
private theorem batchOK_Part0737Block0011 : CropRoute.batchPackets batchRows_Part0737Block0011 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P737L2512S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S7O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S8O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S9O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S10O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S11O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S12O0
namespace FifthStrict.CloudRoute.Crop.P737L2512S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2512S13O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S0O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S1O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S2O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S3O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S4O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S5O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S6O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S7O0
namespace FifthStrict.CloudRoute.Crop.P737L2543S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0011 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0011 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L2543S8O0

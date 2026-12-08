import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P414L84S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,8,12,1,4,7,1,4,0] [0],.corner [1,72057594037927936,6,2,8,12,1,4,7,1,1,0] [0],.corner [1,72057594037927936,6,2,8,12,1,4,7,2,1,4,1,1,12,1,0,0] [0],.land 414 84 0 0],[0,1,2,3,-9,6237211665050792,-7,1630167596831328,-6,-20806024994661773]⟩
def localLedger : Ledger := fun key => if key = (414,84,0,0) then some [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20806024994661773,-16318180760227671),(1630167596831328,4305441243766194),(0,2719696793371278),(6237211665050792,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P414L84S0O0
namespace FifthStrict.CloudRoute.Crop.P414L84S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,12,1,4,11,7,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,2,8,12,9,1,4,7,2,1,5,1,1,12,1,0,0] [0],.land 414 84 1 0],[0,1,2,-9,5267266729560396,-7,733148549387017]⟩
def localLedger : Ledger := fun key => if key = (414,84,1,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(733148549387017,4305441243766194),(0,2719696793371278),(5267266729560396,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P414L84S1O0
namespace FifthStrict.CloudRoute.Crop.P414L114S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,9,10,11,2,1,5,1,1,5,1,0,0] [0],.land 414 114 0 0,.corner [1,72057594037927936,6,2,5,1,9,10,11,0] [0]],[0,1,2,-9,12382645013727358,-7,1688871477542147]⟩
def localLedger : Ledger := fun key => if key = (414,114,0,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(1688871477542147,4305441243766194),(0,2719696793371278),(8610882487532388,12382645013727358)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S0O0
namespace FifthStrict.CloudRoute.Crop.P414L114S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,5,12,1,9,10,11,7,2,1,5,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,2,5,1,9,10,7,1,1,0] [10,0,0],.corner [1,72057594037927936,6,2,5,1,9,10,11,2,1,4,1,1,1,1,0,0] [0],.land 414 114 1 0,.corner [1,72057594037927936,6,2,5,1,9,10,11,0] [0]],[0,1,-3,208690013684838987,2,3,4,-9,11246757924351077,-7,3260072183444418,-6,-20265343720101943]⟩
def localLedger : Ledger := fun key => if key = (414,114,1,0) then some [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20265343720101943,-16318180760227671),(3260072183444418,4305441243766194),(0,2719696793371278),(8610882487532388,11246757924351077)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S1O0
namespace FifthStrict.CloudRoute.Crop.P414L114S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 414 114 2 0,.corner [1,72057594037927936,7,2,3,1,9,10,11,7,2,0,3,1,1,3,1,0,0] [0]],[0,1,-9,12759506230545721]⟩
def localLedger : Ledger := fun key => if key = (414,114,2,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12759506230545721)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S2O0
namespace FifthStrict.CloudRoute.Crop.P414L114S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,9,10,11,2,1,5,1,1,5,1,0,0] [0],.land 414 114 3 0,.corner [1,72057594037927936,6,2,5,1,9,10,11,0] [0]],[0,1,2,-9,12677404528474847,-7,510179295003575]⟩
def localLedger : Ledger := fun key => if key = (414,114,3,0) then some [(0,4716158501352293),(113187804032455044,127336279536511924),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(510179295003575,4305441243766194),(0,2719696793371278),(8610882487532388,12677404528474847)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S3O0
namespace FifthStrict.CloudRoute.Crop.P414L114S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 414 114 4 0,.corner [1,72057594037927936,7,2,8,3,1,9,10,11,2,1,5,1,1,3,1,0,0] [0]],[0,1,-9,12790554406664784]⟩
def localLedger : Ledger := fun key => if key = (414,114,4,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12790554406664784)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S4O0
namespace FifthStrict.CloudRoute.Crop.P414L114S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,12,1,10,11,7,2,1,4,1,1,12,1,0,0] [0],.land 414 114 5 0,.corner [1,72057594037927936,8,2,8,3,1,9,10,11,7,2,1,5,1,1,3,1,0,0] [0]],[0,1,2,-9,12256721485842318,-7,76189376480062]⟩
def localLedger : Ledger := fun key => if key = (414,114,5,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(76189376480062,4305441243766194),(0,2719696793371278),(8610882487532388,12256721485842318)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S5O0
namespace FifthStrict.CloudRoute.Crop.P414L114S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.land 414 114 6 0,.corner [1,72057594037927936,7,2,8,5,1,9,10,11,2,1,5,1,1,5,1,0,0] [0]],[0,1,-9,12701115079793027]⟩
def localLedger : Ledger := fun key => if key = (414,114,6,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12701115079793027)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S6O0
namespace FifthStrict.CloudRoute.Crop.P414L114S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,2719696793371278),(8610882487532388,12916323731298582)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,8,12,1,10,11,1,4,0] [0],.land 414 114 7 0,.corner [1,72057594037927936,7,2,8,3,1,9,10,11,2,1,5,1,1,3,1,0,0] [0]],[0,1,2,-9,12163194331660789,-7,684781330540938]⟩
def localLedger : Ledger := fun key => if key = (414,114,7,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(684781330540938,4305441243766194),(0,2719696793371278),(8610882487532388,12163194331660789)] else (none)
end FifthStrict.CloudRoute.Crop.P414L114S7O0
namespace FifthStrict.CloudRoute.Crop.P414L297S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(225933468205408311,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(0,1359848396685639),(1883630544147709,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,12,1,4,7,1,4,0] [0],.land 414 297 0 0,.corner [1,72057594037927936,5,0,2,12,1,4,0] [0]],[0,1,-7,6695415096898870,2,-5,8491168162525597]⟩
def localLedger : Ledger := fun key => if key = (414,297,0,0) then some [(0,1179039625338073),(120262041784483484,123799160660497704),(225933468205408311,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8491168162525597),(-6799241983428197,-5439393586742557),(6695415096898870,8610882487532388),(0,1359848396685639),(1883630544147709,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P414L297S0O0
namespace FifthStrict.CloudRoute.Crop.P414L311S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,12,1,4,7,1,1,0] [0],.land 414 311 2 0],[0,1,-7,5575094609562603]⟩
def localLedger : Ledger := fun key => if key = (414,311,2,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(5575094609562603,8610882487532388),(0,1359848396685639),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P414L311S2O0
namespace FifthStrict.CloudRoute.Crop.P414L329S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,12,1,4,10,1,4,0] [0],.land 414 329 1 0],[0,1,-7,5457825198721518]⟩
def localLedger : Ledger := fun key => if key = (414,329,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(5457825198721518,8610882487532388),(0,1359848396685639),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P414L329S1O0
namespace FifthStrict.CloudRoute.Crop.P414L336S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,12,1,9,4,10,2,0,4,1,1,8,1,0,0] [0],.land 414 336 0 0,.corner [1,72057594037927936,7,0,8,5,12,1,4,10,1,4,0] [0]],[0,1,-7,4531539959458702,2,-5,5964031958565784]⟩
def localLedger : Ledger := fun key => if key = (414,336,0,0) then some [(0,1179039625338073),(123799160660497704,127336279536511924),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,5964031958565784),(-2719696793371279,0),(4531539959458702,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P414L336S0O0
namespace FifthStrict.CloudRoute.Crop.P414L336S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 414 336 1 0,.corner [1,72057594037927936,7,0,8,5,12,1,4,10,1,4,0] [0]],[0,1,-5,6157973531766986]⟩
def localLedger : Ledger := fun key => if key = (414,336,1,0) then some [(0,1179039625338073),(120262041784483484,123799160660497704),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,6157973531766986),(-2719696793371279,0),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P414L336S1O0
namespace FifthStrict.CloudRoute.Crop.P414L770S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,12,1,4,7,1,3,0] [0],.land 414 770 1 0],[0,1,-7,5699511413156311]⟩
def localLedger : Ledger := fun key => if key = (414,770,1,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(5699511413156311,8610882487532388),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P414L770S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0414Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P414L84S0O0.localLedger,P414L84S0O0.packet,P414L84S0O0.box),(P414L84S1O0.localLedger,P414L84S1O0.packet,P414L84S1O0.box),(P414L114S0O0.localLedger,P414L114S0O0.packet,P414L114S0O0.box),(P414L114S1O0.localLedger,P414L114S1O0.packet,P414L114S1O0.box),(P414L114S2O0.localLedger,P414L114S2O0.packet,P414L114S2O0.box),(P414L114S3O0.localLedger,P414L114S3O0.packet,P414L114S3O0.box),(P414L114S4O0.localLedger,P414L114S4O0.packet,P414L114S4O0.box),(P414L114S5O0.localLedger,P414L114S5O0.packet,P414L114S5O0.box),(P414L114S6O0.localLedger,P414L114S6O0.packet,P414L114S6O0.box),(P414L114S7O0.localLedger,P414L114S7O0.packet,P414L114S7O0.box),(P414L297S0O0.localLedger,P414L297S0O0.packet,P414L297S0O0.box),(P414L311S2O0.localLedger,P414L311S2O0.packet,P414L311S2O0.box),(P414L329S1O0.localLedger,P414L329S1O0.packet,P414L329S1O0.box),(P414L336S0O0.localLedger,P414L336S0O0.packet,P414L336S0O0.box),(P414L336S1O0.localLedger,P414L336S1O0.packet,P414L336S1O0.box),(P414L770S1O0.localLedger,P414L770S1O0.packet,P414L770S1O0.box)]
private theorem batchOK_Part0414Block0000 : CropRoute.batchPackets batchRows_Part0414Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P414L84S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L84S0O0
namespace FifthStrict.CloudRoute.Crop.P414L84S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L84S1O0
namespace FifthStrict.CloudRoute.Crop.P414L114S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S0O0
namespace FifthStrict.CloudRoute.Crop.P414L114S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S1O0
namespace FifthStrict.CloudRoute.Crop.P414L114S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S2O0
namespace FifthStrict.CloudRoute.Crop.P414L114S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S3O0
namespace FifthStrict.CloudRoute.Crop.P414L114S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S4O0
namespace FifthStrict.CloudRoute.Crop.P414L114S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S5O0
namespace FifthStrict.CloudRoute.Crop.P414L114S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S6O0
namespace FifthStrict.CloudRoute.Crop.P414L114S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L114S7O0
namespace FifthStrict.CloudRoute.Crop.P414L297S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L297S0O0
namespace FifthStrict.CloudRoute.Crop.P414L311S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L311S2O0
namespace FifthStrict.CloudRoute.Crop.P414L329S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L329S1O0
namespace FifthStrict.CloudRoute.Crop.P414L336S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L336S0O0
namespace FifthStrict.CloudRoute.Crop.P414L336S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L336S1O0
namespace FifthStrict.CloudRoute.Crop.P414L770S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0414Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0414Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P414L770S1O0

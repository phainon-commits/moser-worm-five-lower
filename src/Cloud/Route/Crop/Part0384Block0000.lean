import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P384L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,2,5,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,11,8,2,5,1,6,10,2,3,5,1,1,1,1,0,2,0,2,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,11,0,8,2,5,1,10,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.corner [1,72057594037927936,7,11,8,2,12,1,6,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,0,2,1,10,0] [0]],[0,1,-7,-8610882487532389,2,-8,-16318180760227671,2,-9,-1076360310941549,3,2,-9,-1076360310941549,-1,66026219018932111,4,5,-7,-8610882487532389,6,-8,-16318180760227671,2,-9,-1076360310941549,3,2,-9,-1076360310941549,-1,66026219018932111,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L62S0O0
namespace FifthStrict.CloudRoute.Crop.P384L62S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,2,5,1,10,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,2,12,1,10,0] [0],.corner [1,72057594037927936,7,11,8,2,12,1,6,10,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,9,11,0,8,2,12,9,1,6,10,2,0,4,1,1,0,1,0,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,5,11,8,12,1,10,0] [0]],[0,1,-7,-8610882487532389,0,2,-7,-8610882487532389,-8,-19037877553598949,0,3,-7,-8610882487532389,1,-8,-13598483966856393,-8,-16318180760227671,4,-1,66026219018932111,5,-2,127336279536511924]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L62S1O0
namespace FifthStrict.CloudRoute.Crop.P384L664S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,8,2,1,6,7,10,2,1,4,1,1,2,1,0,0] [0],.land 384 664 1 0,.corner [1,72057594037927936,7,11,8,2,1,6,7,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,2,-7,-2497173215206961,-5,-8515013461544628]⟩
def localLedger : Ledger := fun key => if key = (384,664,1,0) then some [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8515013461544628,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-2497173215206961),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S1O0
namespace FifthStrict.CloudRoute.Crop.P384L664S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 384 664 2 0,.corner [1,72057594037927936,6,11,2,1,6,7,10,0] [0]],[0,1,-7,-465707509691187]⟩
def localLedger : Ledger := fun key => if key = (384,664,2,0) then some [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-465707509691187),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S2O0
namespace FifthStrict.CloudRoute.Crop.P384L664S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.land 384 664 3 0],[0,1,-7,-15881250171291469]⟩
def localLedger : Ledger := fun key => if key = (384,664,3,0) then some [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-15881250171291469,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S3O0
namespace FifthStrict.CloudRoute.Crop.P384L664S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.land 384 664 4 0],[0,1,-7,-14229839275161820]⟩
def localLedger : Ledger := fun key => if key = (384,664,4,0) then some [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-14229839275161820,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S4O0
namespace FifthStrict.CloudRoute.Crop.P384L664S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,8,5,1,3,4,10,2,0,3,1,1,8,1,0,0] [0],.land 384 664 5 0],[0,1,-7,-11283920187324258]⟩
def localLedger : Ledger := fun key => if key = (384,664,5,0) then some [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-11283920187324258,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S5O0
namespace FifthStrict.CloudRoute.Crop.P384L664S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,11,8,1,10,0] [0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0],.corner [1,72057594037927936,5,11,7,8,1,10,0] [0]],[0,1,-7,-12916323731298583,2,1,-7,-12916323731298583,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L664S6O0
namespace FifthStrict.CloudRoute.Crop.P384L664S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0],.corner [1,72057594037927936,4,11,8,1,10,0] [0]],[0,1,-7,-12916323731298583,2,1,-7,-12916323731298583,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L664S7O0
namespace FifthStrict.CloudRoute.Crop.P384L664S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.land 384 664 8 0],[0,1,-7,-14458547196334441]⟩
def localLedger : Ledger := fun key => if key = (384,664,8,0) then some [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-14458547196334441,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S8O0
namespace FifthStrict.CloudRoute.Crop.P384L664S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.land 384 664 9 0],[0,1,-7,-14546434402630621]⟩
def localLedger : Ledger := fun key => if key = (384,664,9,0) then some [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-14546434402630621,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L664S9O0
namespace FifthStrict.CloudRoute.Crop.P384L664S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,5,1,10,0] [0],.corner [1,72057594037927936,5,11,8,1,6,10,0] [0],.corner [1,72057594037927936,4,11,8,1,10,0] [0]],[0,1,-7,-12916323731298583,2,1,-7,-12916323731298583,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L664S10O0
namespace FifthStrict.CloudRoute.Crop.P384L664S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,45636532985554432,6,2,1,3,4,10,11,0,7692982875288064,6,2,1,6,4,10,11,0,18728078177085440,6,11,2,12,1,6,10,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P384L664S11O0
namespace FifthStrict.CloudRoute.Crop.P384L964S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,5,12,1,10,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,12,1,6,4,2,0,3,1,1,8,1,0,0] [0],.land 384 964 0 0,.corner [1,72057594037927936,7,0,8,2,12,1,6,4,1,5,0] [0]],[0,1,2,-9,-1555123936096469,3,-7,-9219973800719947,-7,-12298357804829313]⟩
def localLedger : Ledger := fun key => if key = (384,964,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12298357804829313,-9219973800719947),(-5439393586742557,-2719696793371279),(-1555123936096469,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L964S0O0
namespace FifthStrict.CloudRoute.Crop.P384L964S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,2,5,12,1,10,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,8,2,12,1,6,4,2,0,3,1,1,8,1,0,0] [0],.land 384 964 1 0,.corner [1,72057594037927936,8,0,8,2,12,1,6,10,4,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,-1727653595229301,3,-7,-9426277574754296,-7,-12763800142574441]⟩
def localLedger : Ledger := fun key => if key = (384,964,1,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12763800142574441,-9426277574754296),(-5439393586742557,-2719696793371279),(-1727653595229301,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L964S1O0
namespace FifthStrict.CloudRoute.Crop.P384L988S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,12,1,4,0] [0],.corner [1,72057594037927936,9,0,11,8,2,5,12,1,6,4,2,1,6,1,1,8,1,2,0,3,1,1,8,1,0,0,0] [0],.land 384 988 0 0],[0,1,2,-9,-1587933920389759,-7,-10582275938626563]⟩
def localLedger : Ledger := fun key => if key = (384,988,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-10582275938626563,-8610882487532389),(-5439393586742557,-2719696793371279),(-1587933920389759,0)] else (none)
end FifthStrict.CloudRoute.Crop.P384L988S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0384Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P384L62S0O0.localLedger,P384L62S0O0.packet,P384L62S0O0.box),(P384L62S1O0.localLedger,P384L62S1O0.packet,P384L62S1O0.box),(P384L664S1O0.localLedger,P384L664S1O0.packet,P384L664S1O0.box),(P384L664S2O0.localLedger,P384L664S2O0.packet,P384L664S2O0.box),(P384L664S3O0.localLedger,P384L664S3O0.packet,P384L664S3O0.box),(P384L664S4O0.localLedger,P384L664S4O0.packet,P384L664S4O0.box),(P384L664S5O0.localLedger,P384L664S5O0.packet,P384L664S5O0.box),(P384L664S6O0.localLedger,P384L664S6O0.packet,P384L664S6O0.box),(P384L664S7O0.localLedger,P384L664S7O0.packet,P384L664S7O0.box),(P384L664S8O0.localLedger,P384L664S8O0.packet,P384L664S8O0.box),(P384L664S9O0.localLedger,P384L664S9O0.packet,P384L664S9O0.box),(P384L664S10O0.localLedger,P384L664S10O0.packet,P384L664S10O0.box),(P384L664S11O0.localLedger,P384L664S11O0.packet,P384L664S11O0.box),(P384L964S0O0.localLedger,P384L964S0O0.packet,P384L964S0O0.box),(P384L964S1O0.localLedger,P384L964S1O0.packet,P384L964S1O0.box),(P384L988S0O0.localLedger,P384L988S0O0.packet,P384L988S0O0.box)]
private theorem batchOK_Part0384Block0000 : CropRoute.batchPackets batchRows_Part0384Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P384L62S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L62S0O0
namespace FifthStrict.CloudRoute.Crop.P384L62S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L62S1O0
namespace FifthStrict.CloudRoute.Crop.P384L664S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S1O0
namespace FifthStrict.CloudRoute.Crop.P384L664S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S2O0
namespace FifthStrict.CloudRoute.Crop.P384L664S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S3O0
namespace FifthStrict.CloudRoute.Crop.P384L664S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S4O0
namespace FifthStrict.CloudRoute.Crop.P384L664S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S5O0
namespace FifthStrict.CloudRoute.Crop.P384L664S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S6O0
namespace FifthStrict.CloudRoute.Crop.P384L664S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S7O0
namespace FifthStrict.CloudRoute.Crop.P384L664S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S8O0
namespace FifthStrict.CloudRoute.Crop.P384L664S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S9O0
namespace FifthStrict.CloudRoute.Crop.P384L664S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S10O0
namespace FifthStrict.CloudRoute.Crop.P384L664S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L664S11O0
namespace FifthStrict.CloudRoute.Crop.P384L964S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L964S0O0
namespace FifthStrict.CloudRoute.Crop.P384L964S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L964S1O0
namespace FifthStrict.CloudRoute.Crop.P384L988S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0384Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0384Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P384L988S0O0

import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L129S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 382 129 2 0],[0,1,-7,4484198120175783]⟩
def localLedger : Ledger := fun key => if key = (382,129,2,0) then some [(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L129S2O0
namespace FifthStrict.CloudRoute.Crop.P382L129S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 382 129 3 0],[0,1,-7,4437874454696621]⟩
def localLedger : Ledger := fun key => if key = (382,129,3,0) then some [(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4437874454696621,6458161865649291),(0,2719696793371278),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P382L129S3O0
namespace FifthStrict.CloudRoute.Crop.P382L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 132 0 0,.corner [1,72057594037927936,8,0,2,10,1,11,6,4,7,2,1,5,1,1,10,1,0,0] [0]],[0,1,-7,7105128091415066]⟩
def localLedger : Ledger := fun key => if key = (382,132,0,0) then some [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L132S0O0
namespace FifthStrict.CloudRoute.Crop.P382L132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 132 1 0,.corner [1,72057594037927936,8,0,2,5,3,1,11,4,12,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,1,1,0] [0]],[0,1,-9,4192459980346306,2,-7,7105102871257153]⟩
def localLedger : Ledger := fun key => if key = (382,132,1,0) then some [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105102871257153),(0,2719696793371278),(0,4192459980346306)] else (none)
end FifthStrict.CloudRoute.Crop.P382L132S1O0
namespace FifthStrict.CloudRoute.Crop.P382L132S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 132 3 0,.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,2,1,5,1,1,3,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-7,8518216421599614]⟩
def localLedger : Ledger := fun key => if key = (382,132,3,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L132S3O0
namespace FifthStrict.CloudRoute.Crop.P382L132S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 132 7 0,.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,2,1,5,1,1,3,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-7,8447234647440672]⟩
def localLedger : Ledger := fun key => if key = (382,132,7,0) then some [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L132S7O0
namespace FifthStrict.CloudRoute.Crop.P382L148S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 148 0 0,.corner [1,72057594037927936,10,0,8,2,5,3,1,11,4,7,12,2,0,5,1,1,8,1,2,3,5,1,1,3,1,0,0,2,0,3,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,1,11,4,7,2,1,5,1,1,3,1,0,0] [0]],[0,1,-9,4216135944019348,2,-7,6753738513513170]⟩
def localLedger : Ledger := fun key => if key = (382,148,0,0) then some [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6753738513513170),(2719696793371278,5439393586742556),(0,4216135944019348)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S0O0
namespace FifthStrict.CloudRoute.Crop.P382L148S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 148 1 0,.corner [1,72057594037927936,9,0,8,2,5,3,1,11,4,12,2,0,5,1,1,8,1,2,3,5,1,1,3,1,0,0,0] [0],.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,1,1,0] [0]],[0,1,-9,3444770929058376,2,-7,6753698161260509]⟩
def localLedger : Ledger := fun key => if key = (382,148,1,0) then some [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6753698161260509),(0,2719696793371278),(0,3444770929058376)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S1O0
namespace FifthStrict.CloudRoute.Crop.P382L148S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 148 3 0,.corner [1,72057594037927936,9,0,9,2,3,1,11,6,4,7,1,8,0] [0]],[0,1,-7,7848767505918065]⟩
def localLedger : Ledger := fun key => if key = (382,148,3,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,7848767505918065),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S3O0
namespace FifthStrict.CloudRoute.Crop.P382L148S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 148 5 0,.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,2,1,5,1,1,3,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-7,8605326126456124]⟩
def localLedger : Ledger := fun key => if key = (382,148,5,0) then some [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8605326126456124),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S5O0
namespace FifthStrict.CloudRoute.Crop.P382L148S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 148 7 0,.corner [1,72057594037927936,9,0,9,2,3,1,11,6,4,7,1,8,0] [0]],[0,1,-7,8605318920696720]⟩
def localLedger : Ledger := fun key => if key = (382,148,7,0) then some [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8605318920696720),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S7O0
namespace FifthStrict.CloudRoute.Crop.P382L148S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,3,1,11,4,12,2,1,5,1,1,3,1,0,0] [0],.land 382 148 9 0],[0,1,-7,5199299124560061]⟩
def localLedger : Ledger := fun key => if key = (382,148,9,0) then some [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(5199299124560061,8610882487532388),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S9O0
namespace FifthStrict.CloudRoute.Crop.P382L148S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,3,1,11,4,12,2,1,5,1,1,3,1,0,0] [0],.land 382 148 10 0],[0,1,-7,5003487656793574]⟩
def localLedger : Ledger := fun key => if key = (382,148,10,0) then some [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5003487656793574,8610882487532388),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S10O0
namespace FifthStrict.CloudRoute.Crop.P382L148S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,3,1,11,4,2,2,5,1,1,3,1,0,0] [0],.land 382 148 11 0],[0,1,-7,5003489818521396]⟩
def localLedger : Ledger := fun key => if key = (382,148,11,0) then some [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5003489818521396,8610882487532388),(0,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P382L148S11O0
namespace FifthStrict.CloudRoute.Crop.P382L149S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 149 0 0,.corner [1,72057594037927936,7,0,2,3,1,11,4,12,0] [0],.corner [1,72057594037927936,9,0,2,3,1,11,6,4,7,12,2,1,5,1,1,3,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-9,4089324666575760,2,-7,7550400788013038]⟩
def localLedger : Ledger := fun key => if key = (382,149,0,0) then some [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,7550400788013038),(2719696793371278,5439393586742556),(0,4089324666575760)] else (none)
end FifthStrict.CloudRoute.Crop.P382L149S0O0
namespace FifthStrict.CloudRoute.Crop.P382L149S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 382 149 1 0,.corner [1,72057594037927936,8,0,2,3,1,11,6,4,12,0] [0],.corner [1,72057594037927936,8,0,2,3,1,6,4,7,12,1,1,0] [0]],[0,1,-9,3213048838727148,2,-7,7550358274032556]⟩
def localLedger : Ledger := fun key => if key = (382,149,1,0) then some [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,7550358274032556),(0,2719696793371278),(0,3213048838727148)] else (none)
end FifthStrict.CloudRoute.Crop.P382L149S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P382L129S2O0.localLedger,P382L129S2O0.packet,P382L129S2O0.box),(P382L129S3O0.localLedger,P382L129S3O0.packet,P382L129S3O0.box),(P382L132S0O0.localLedger,P382L132S0O0.packet,P382L132S0O0.box),(P382L132S1O0.localLedger,P382L132S1O0.packet,P382L132S1O0.box),(P382L132S3O0.localLedger,P382L132S3O0.packet,P382L132S3O0.box),(P382L132S7O0.localLedger,P382L132S7O0.packet,P382L132S7O0.box),(P382L148S0O0.localLedger,P382L148S0O0.packet,P382L148S0O0.box),(P382L148S1O0.localLedger,P382L148S1O0.packet,P382L148S1O0.box),(P382L148S3O0.localLedger,P382L148S3O0.packet,P382L148S3O0.box),(P382L148S5O0.localLedger,P382L148S5O0.packet,P382L148S5O0.box),(P382L148S7O0.localLedger,P382L148S7O0.packet,P382L148S7O0.box),(P382L148S9O0.localLedger,P382L148S9O0.packet,P382L148S9O0.box),(P382L148S10O0.localLedger,P382L148S10O0.packet,P382L148S10O0.box),(P382L148S11O0.localLedger,P382L148S11O0.packet,P382L148S11O0.box),(P382L149S0O0.localLedger,P382L149S0O0.packet,P382L149S0O0.box),(P382L149S1O0.localLedger,P382L149S1O0.packet,P382L149S1O0.box)]
private theorem batchOK_Part0382Block0001 : CropRoute.batchPackets batchRows_Part0382Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L129S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L129S2O0
namespace FifthStrict.CloudRoute.Crop.P382L129S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L129S3O0
namespace FifthStrict.CloudRoute.Crop.P382L132S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L132S0O0
namespace FifthStrict.CloudRoute.Crop.P382L132S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L132S1O0
namespace FifthStrict.CloudRoute.Crop.P382L132S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L132S3O0
namespace FifthStrict.CloudRoute.Crop.P382L132S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L132S7O0
namespace FifthStrict.CloudRoute.Crop.P382L148S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S0O0
namespace FifthStrict.CloudRoute.Crop.P382L148S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S1O0
namespace FifthStrict.CloudRoute.Crop.P382L148S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S3O0
namespace FifthStrict.CloudRoute.Crop.P382L148S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S5O0
namespace FifthStrict.CloudRoute.Crop.P382L148S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S7O0
namespace FifthStrict.CloudRoute.Crop.P382L148S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S9O0
namespace FifthStrict.CloudRoute.Crop.P382L148S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S10O0
namespace FifthStrict.CloudRoute.Crop.P382L148S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L148S11O0
namespace FifthStrict.CloudRoute.Crop.P382L149S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L149S0O0
namespace FifthStrict.CloudRoute.Crop.P382L149S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L149S1O0

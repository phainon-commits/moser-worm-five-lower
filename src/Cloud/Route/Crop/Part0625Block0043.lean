import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L6428S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [6,2,0,10,0,9,12,0,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,10,1,5,0] [6,2,0,10,0,0,0],.corner [1,72057594037927936,6,0,2,10,11,1,5,0] [0],.corner [1,72057594037927936,7,0,2,7,10,11,1,4,0] [0],.corner [1,72057594037927936,6,0,2,7,10,1,5,0] [2,0,0],.corner [1,72057594037927936,6,0,2,10,11,1,5,2,2,5,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,10,11,1,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.corner [1,72057594037927936,6,0,2,7,10,1,4,0] [0]],[0,1,1,2,3,4,-5,-5381801554707744,-3,1768559438007110,-1,58362461454234633,-1,57772941641565597,-2,334257733783343802,5,1,1,6,7,-5,-5381801554707744,8,9,-5,-5381801554707744,-3,5305678314021330,-1,58362461454234633,-1,57772941641565597,-2,334257733783343802,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L6428S2O0
namespace FifthStrict.CloudRoute.Crop.P625L6428S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,8,5,0] [0],.land 625 6428 7 0],[0,1,-5,-5436597031517945]⟩
def localLedger : Ledger := fun key => if key = (625,6428,7,0) then some [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5436597031517945,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6428S7O0
namespace FifthStrict.CloudRoute.Crop.P625L6428S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,11,1,8,5,2,2,6,1,1,10,1,0,0] [0],.land 625 6428 12 0],[0,1,-5,-6433196791618911]⟩
def localLedger : Ledger := fun key => if key = (625,6428,12,0) then some [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6433196791618911,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6428S12O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 6436 1 0],[0,1,-5,-4956901701672115]⟩
def localLedger : Ledger := fun key => if key = (625,6436,1,0) then some [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-4956901701672115,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6436S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.land 625 6436 2 0],[0,1,-5,-5299341005818560]⟩
def localLedger : Ledger := fun key => if key = (625,6436,2,0) then some [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5299341005818560,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6436S2O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 6436 4 0,.corner [1,72057594037927936,7,0,2,10,1,11,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-4404299939330589]⟩
def localLedger : Ledger := fun key => if key = (625,6436,4,0) then some [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4404299939330589),(0,1359848396685639),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6436S4O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-6458161865649292,-5381801554707744),(0,679924198342819),(-6458161865649292,-5381801554707744),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 6437 0 0],[0,1,0,-7,-5458322396120379,-5,-5888586937032133]⟩
def localLedger : Ledger := fun key => if key = (625,6437,0,0) then some [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-5888586937032133,-5381801554707744),(0,679924198342819),(-6458161865649292,-5458322396120379),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6437S0O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-6458161865649292,-5381801554707744),(0,679924198342819),(-6458161865649292,-5381801554707744),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 6437 1 0],[0,1,0,-7,-5445550908153097,-5,-5898239772329453]⟩
def localLedger : Ledger := fun key => if key = (625,6437,1,0) then some [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(4759469388399736,5439393586742556),(-5898239772329453,-5381801554707744),(0,679924198342819),(-6458161865649292,-5445550908153097),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6437S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4079545190056917,4759469388399736),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,5,0] [0],.land 625 6437 10 0],[0,1,-5,-5057543102113008]⟩
def localLedger : Ledger := fun key => if key = (625,6437,10,0) then some [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4079545190056917,4759469388399736),(-5057543102113008,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6437S10O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4759469388399736,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,5,0] [0],.land 625 6437 11 0],[0,1,-5,-5117157790812466]⟩
def localLedger : Ledger := fun key => if key = (625,6437,11,0) then some [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(4759469388399736,5439393586742556),(-5117157790812466,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6437S11O0
namespace FifthStrict.CloudRoute.Crop.P625L6454S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 625 6454 0 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-4406320434267412]⟩
def localLedger : Ledger := fun key => if key = (625,6454,0,0) then some [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4406320434267412),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6454S0O0
namespace FifthStrict.CloudRoute.Crop.P625L6467S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-6054526749046212,-5919981710178518),(2719696793371278,4079545190056917),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 6467 1 0,.corner [1,72057594037927936,7,0,9,2,7,1,5,12,1,3,0] [0]],[0,1,-6,3949122926432104]⟩
def localLedger : Ledger := fun key => if key = (625,6467,1,0) then some [(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-6054526749046212,-5919981710178518),(2719696793371278,3949122926432104),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6467S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6476S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-6189071787913905,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 625 6476 12 0,.corner [1,72057594037927936,8,0,9,2,7,1,8,5,12,1,3,0] [0]],[0,1,-6,5272267526586629]⟩
def localLedger : Ledger := fun key => if key = (625,6476,12,0) then some [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-6189071787913905,-5919981710178518),(4079545190056917,5272267526586629),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6476S12O0
namespace FifthStrict.CloudRoute.Crop.P625L6481S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.land 625 6481 7 0,.corner [1,72057594037927936,5,0,2,10,1,5,0] [0]],[0,1,-9,-4141494364659220,2,-8,2457287175179148]⟩
def localLedger : Ledger := fun key => if key = (625,6481,7,0) then some [(62489100142917890,63668139768255964),(334257733783343802,335142013502347357),(0,3537118876014220),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2457287175179148),(-4141494364659220,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6481S7O0
namespace FifthStrict.CloudRoute.Crop.P625L6484S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.corner [1,72057594037927936,8,0,9,2,10,11,1,3,5,2,0,4,1,1,9,1,0,0] [0],.land 625 6484 11 0,.corner [1,72057594037927936,7,0,2,10,11,1,3,5,1,2,0] [0]],[0,1,2,-9,-4276666484739029,3,-8,5343107347285316,-5,-5791983644161125]⟩
def localLedger : Ledger := fun key => if key = (625,6484,11,0) then some [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5791983644161125,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5343107347285316),(-4276666484739029,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6484S11O0
namespace FifthStrict.CloudRoute.Crop.P625L6487S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [5,21926452825939200,7,1,5,12,0,9,6,2,2,1,4,1,1,12,1,0,0,3255861850379776,6,0,2,7,1,4,5,0,26680742291060736,7,0,2,7,10,1,4,5,0,5657600776050432,6,5,0,9,2,10,1,0,14536936294497792,6,2,1,11,5,12,0,2,0,3,1,1,1,1,0,0] [0],.land 625 6487 4 0],[0,1,-5,-5672617357333536]⟩
def localLedger : Ledger := fun key => if key = (625,6487,4,0) then some [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5672617357333536,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P625L6487S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0043 : List (Ledger × CropRoute.Packet × Box) := [(P625L6428S2O0.localLedger,P625L6428S2O0.packet,P625L6428S2O0.box),(P625L6428S7O0.localLedger,P625L6428S7O0.packet,P625L6428S7O0.box),(P625L6428S12O0.localLedger,P625L6428S12O0.packet,P625L6428S12O0.box),(P625L6436S1O0.localLedger,P625L6436S1O0.packet,P625L6436S1O0.box),(P625L6436S2O0.localLedger,P625L6436S2O0.packet,P625L6436S2O0.box),(P625L6436S4O0.localLedger,P625L6436S4O0.packet,P625L6436S4O0.box),(P625L6437S0O0.localLedger,P625L6437S0O0.packet,P625L6437S0O0.box),(P625L6437S1O0.localLedger,P625L6437S1O0.packet,P625L6437S1O0.box),(P625L6437S10O0.localLedger,P625L6437S10O0.packet,P625L6437S10O0.box),(P625L6437S11O0.localLedger,P625L6437S11O0.packet,P625L6437S11O0.box),(P625L6454S0O0.localLedger,P625L6454S0O0.packet,P625L6454S0O0.box),(P625L6467S1O0.localLedger,P625L6467S1O0.packet,P625L6467S1O0.box),(P625L6476S12O0.localLedger,P625L6476S12O0.packet,P625L6476S12O0.box),(P625L6481S7O0.localLedger,P625L6481S7O0.packet,P625L6481S7O0.box),(P625L6484S11O0.localLedger,P625L6484S11O0.packet,P625L6484S11O0.box),(P625L6487S4O0.localLedger,P625L6487S4O0.packet,P625L6487S4O0.box)]
private theorem batchOK_Part0625Block0043 : CropRoute.batchPackets batchRows_Part0625Block0043 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L6428S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6428S2O0
namespace FifthStrict.CloudRoute.Crop.P625L6428S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6428S7O0
namespace FifthStrict.CloudRoute.Crop.P625L6428S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6428S12O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6436S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6436S2O0
namespace FifthStrict.CloudRoute.Crop.P625L6436S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6436S4O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6437S0O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6437S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6437S10O0
namespace FifthStrict.CloudRoute.Crop.P625L6437S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6437S11O0
namespace FifthStrict.CloudRoute.Crop.P625L6454S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6454S0O0
namespace FifthStrict.CloudRoute.Crop.P625L6467S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6467S1O0
namespace FifthStrict.CloudRoute.Crop.P625L6476S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6476S12O0
namespace FifthStrict.CloudRoute.Crop.P625L6481S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6481S7O0
namespace FifthStrict.CloudRoute.Crop.P625L6484S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6484S11O0
namespace FifthStrict.CloudRoute.Crop.P625L6487S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0043 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0043 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L6487S4O0

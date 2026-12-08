import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P386L1393S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 10 0,.corner [1,72057594037927936,6,11,0,2,1,6,10,1,3,0] [0]],[0,1,-7,-3162686345102158]⟩
def localLedger : Ledger := fun key => if key = (386,1393,10,0) then some [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3162686345102158),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S10O0
namespace FifthStrict.CloudRoute.Crop.P386L1603S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 386 1603 0 0,.corner [1,72057594037927936,7,11,8,2,5,1,10,4,2,0,3,1,1,8,1,0,0] [0]],[0,1,-9,2078380243266048]⟩
def localLedger : Ledger := fun key => if key = (386,1603,0,0) then some [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2078380243266048)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1603S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,8,2,5,1,3,10,2,0,3,1,1,8,1,0,0] [0],.land 386 1951 0 0],[0,1,-7,-5911450091044427]⟩
def localLedger : Ledger := fun key => if key = (386,1951,0,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5911450091044427,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1951S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,8,2,5,1,3,10,2,1,5,1,1,2,1,0,0] [0],.land 386 1951 1 0],[0,1,-7,-6774575407981118]⟩
def localLedger : Ledger := fun key => if key = (386,1951,1,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-6774575407981118,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1951S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,2,5,1,10,2,0,3,1,1,8,1,0,0] [0],.land 386 1951 2 0,.corner [1,72057594037927936,7,11,0,8,2,1,6,10,1,4,0] [0]],[0,1,2,-7,-1189670877566,-7,-8519822585370719]⟩
def localLedger : Ledger := fun key => if key = (386,1951,2,0) then some [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8519822585370719,-1189670877566),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1951S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,2,1,3,10,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,11,8,2,5,1,3,10,2,0,3,1,1,8,1,0,0] [0],.land 386 1951 3 0,.corner [2,60202342547014400,5,11,0,2,1,10,0,11855251490913536,4,0,2,1,4,0] [0],.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,3,-9,6433621210847795,4,-7,-1339793507256988,-7,-7508766630753864,-6,-20639582761073266]⟩
def localLedger : Ledger := fun key => if key = (386,1951,3,0) then some [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20639582761073266,-10878787173485114),(-7508766630753864,-1339793507256988),(-10878787173485114,-8159090380113836),(4305441243766194,6433621210847795)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1951S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,60202342547014400,5,11,0,2,1,10,0,11855251490913536,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,11,8,2,1,3,10,1,1,0] [0],.corner [1,72057594037927936,7,11,8,2,5,1,3,10,2,1,4,1,1,2,1,0,0] [0],.land 386 1951 4 0],[0,1,2,3,0,-9,6419944679499396,-7,-6061066876425078,-6,-20227986901624860,-5,-1437494237285194]⟩
def localLedger : Ledger := fun key => if key = (386,1951,4,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-1437494237285194,0),(-20227986901624860,-10878787173485114),(-6061066876425078,0),(-10878787173485114,-8159090380113836),(4305441243766194,6419944679499396)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1951S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,53359808838572544,5,11,0,2,1,10,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,11,8,2,1,3,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L1951S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,8,2,5,1,10,4,2,1,5,1,1,8,1,0,0] [0],.land 386 1964 0 0],[0,1,-7,-4934710845012194]⟩
def localLedger : Ledger := fun key => if key = (386,1964,0,0) then some [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4934710845012194,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,2,1,10,0] [0],.corner [1,72057594037927936,7,11,0,8,2,5,1,10,2,0,3,1,1,0,1,0,0] [0],.land 386 1964 1 0],[0,1,2,-7,-5746866943382098,-6,-20319213256828757]⟩
def localLedger : Ledger := fun key => if key = (386,1964,1,0) then some [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,7,11,0,8,2,5,1,10,2,0,4,1,1,0,1,0,0] [0],.land 386 1964 2 0,.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,3,-7,-666777020094621,-7,-7706886103257385,-5,-2144658097686194]⟩
def localLedger : Ledger := fun key => if key = (386,1964,2,0) then some [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-7706886103257385,-666777020094621),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,11,0,8,2,1,10,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,11,0,8,2,5,1,10,1,6,0] [0],.land 386 1964 3 0,.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,11,0,8,2,1,10,2,1,4,1,1,8,1,0,0] [0]],[0,1,2,3,0,-9,5477891076933261,4,-7,-2730527410043149,-7,-6304784394435801,-6,-16416950104375458,-5,-1415755181739892,5,-4,-11010438559520228]⟩
def localLedger : Ledger := fun key => if key = (386,1964,3,0) then some [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-11010438559520228),(-1415755181739892,0),(-16416950104375458,-10878787173485114),(-6304784394435801,-2730527410043149),(-8159090380113836,-5439393586742557),(4305441243766194,5477891076933261)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,11,0,8,5,1,10,1,5,0] [0],.land 386 1964 4 0,.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,2,3,-7,-2034136159950819,-7,-7278791216502115,-5,-2144658097686194]⟩
def localLedger : Ledger := fun key => if key = (386,1964,4,0) then some [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-7278791216502115,-2034136159950819),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,1,4,1,1,8,1,0,0] [6,1,0,0,0],.corner [1,72057594037927936,6,11,0,8,5,1,10,1,5,0] [0],.land 386 1964 5 0,.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,11,0,8,2,1,6,10,2,1,4,1,1,8,1,0,0] [0]],[0,1,2,3,0,-9,5049223332305389,4,-7,-4905750177392410,-7,-7291648453006302,-6,-14576219409126199,-5,-1338284621237834,5,-4,-12618020424076308]⟩
def localLedger : Ledger := fun key => if key = (386,1964,5,0) then some [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-16318180760227671,-12618020424076308),(-1338284621237834,0),(-14576219409126199,-10878787173485114),(-7291648453006302,-4905750177392410),(-8159090380113836,-5439393586742557),(4305441243766194,5049223332305389)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1964S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1978S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,0,8,2,5,1,3,10,2,0,4,1,1,0,1,0,0] [0],.land 386 1978 0 0],[0,1,-7,-5875685745395582]⟩
def localLedger : Ledger := fun key => if key = (386,1978,0,0) then some [(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5875685745395582,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1978S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1978S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,4,0,8,2,5,1,10,2,0,4,1,1,0,1,0,0] [0],.land 386 1978 1 0],[0,1,-7,-8146353119503721]⟩
def localLedger : Ledger := fun key => if key = (386,1978,1,0) then some [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8146353119503721,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1978S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0386Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P386L1393S10O0.localLedger,P386L1393S10O0.packet,P386L1393S10O0.box),(P386L1603S0O0.localLedger,P386L1603S0O0.packet,P386L1603S0O0.box),(P386L1951S0O0.localLedger,P386L1951S0O0.packet,P386L1951S0O0.box),(P386L1951S1O0.localLedger,P386L1951S1O0.packet,P386L1951S1O0.box),(P386L1951S2O0.localLedger,P386L1951S2O0.packet,P386L1951S2O0.box),(P386L1951S3O0.localLedger,P386L1951S3O0.packet,P386L1951S3O0.box),(P386L1951S4O0.localLedger,P386L1951S4O0.packet,P386L1951S4O0.box),(P386L1951S5O0.localLedger,P386L1951S5O0.packet,P386L1951S5O0.box),(P386L1964S0O0.localLedger,P386L1964S0O0.packet,P386L1964S0O0.box),(P386L1964S1O0.localLedger,P386L1964S1O0.packet,P386L1964S1O0.box),(P386L1964S2O0.localLedger,P386L1964S2O0.packet,P386L1964S2O0.box),(P386L1964S3O0.localLedger,P386L1964S3O0.packet,P386L1964S3O0.box),(P386L1964S4O0.localLedger,P386L1964S4O0.packet,P386L1964S4O0.box),(P386L1964S5O0.localLedger,P386L1964S5O0.packet,P386L1964S5O0.box),(P386L1978S0O0.localLedger,P386L1978S0O0.packet,P386L1978S0O0.box),(P386L1978S1O0.localLedger,P386L1978S1O0.packet,P386L1978S1O0.box)]
private theorem batchOK_Part0386Block0005 : CropRoute.batchPackets batchRows_Part0386Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P386L1393S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S10O0
namespace FifthStrict.CloudRoute.Crop.P386L1603S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1603S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1951S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1951S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1964S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1964S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1978S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1978S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1978S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1978S1O0

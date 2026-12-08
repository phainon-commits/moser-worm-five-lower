import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L7553S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,8,5,1,4,0] [0],.land 0 7553 2 0,.corner [1,72057594037927936,5,8,5,1,11,4,0] [0]],[0,1,-7,-15512318172121040,2,-5,-10811960240198398]⟩
def localLedger : Ledger := fun key => if key = (0,7553,2,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10811960240198398),(-21757574346970227,-19037877553598949),(-15512318172121040,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7553S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7553S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59564738536156672,4,4,9,2,1,0,12492855501771264,5,4,9,2,1,11,0] [9,0,12,4,0,0,0],.land 0 7553 4 0,.corner [1,72057594037927936,5,4,9,2,5,1,0] [0]],[0,1,-7,-15413269244508385,0,-6,-17024363916773813,2,-5,-12005540242241146]⟩
def localLedger : Ledger := fun key => if key = (0,7553,4,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-12005540242241146),(-19037877553598949,-17024363916773813),(-15413269244508385,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7553S4O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-5099431487571148,-4759469388399738),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59059241135074560,4,4,9,2,1,0,12998352902853376,5,4,9,2,1,11,0] [0],.land 0 7561 0 0,.corner [1,72057594037927936,7,4,9,5,2,1,11,12,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-9,-2273747115677320,-5,-12756136817448508]⟩
def localLedger : Ledger := fun key => if key = (0,7561,0,0) then some [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-12756136817448508,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-5099431487571148,-4759469388399738),(-3229080932824647,-2273747115677320)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7561S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 7561 1 0,.corner [1,72057594037927936,6,4,9,2,1,11,7,2,1,4,1,1,2,1,0,0] [0]],[0,1,-7,-12954949484006673]⟩
def localLedger : Ledger := fun key => if key = (0,7561,1,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-12954949484006673),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7561S1O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-20397725950284588,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,59059241135074560,4,4,9,2,1,0,12998352902853376,5,4,9,2,1,11,0] [0],.corner [1,72057594037927936,6,4,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 0 7561 2 0,.corner [1,72057594037927936,6,4,9,5,1,11,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,-7,-15118600522329384,3,-6,-19716397439505961,-5,-12886200774686968]⟩
def localLedger : Ledger := fun key => if key = (0,7561,2,0) then some [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12886200774686968,-11839963420357035),(-20397725950284588,-19716397439505961),(-15118600522329384,-15069044353181680),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7561S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,9,5,2,1,11,7,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,4,9,5,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 0 7561 3 0,.corner [1,72057594037927936,7,4,9,5,2,1,11,7,2,1,4,1,1,5,1,0,0] [0]],[0,1,2,3,-7,-13633262924906767,-7,-14797567367643787,-5,-12565166899425430]⟩
def localLedger : Ledger := fun key => if key = (0,7561,3,0) then some [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12565166899425430,-11839963420357035),(-20397725950284588,-19037877553598949),(-14797567367643787,-13633262924906767),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7561S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7567S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,8,5,1,0] [0],.land 0 7567 2 0],[0,1,-7,-14941334517540439]⟩
def localLedger : Ledger := fun key => if key = (0,7567,2,0) then some [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14941334517540439,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7567S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,5,6,1,4,0] [0],.land 0 7572 0 0,.corner [1,72057594037927936,6,8,5,6,1,4,0,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-15934955416703877,2,-5,-10880012873159698]⟩
def localLedger : Ledger := fun key => if key = (0,7572,0,0) then some [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-12916323731298583,-10880012873159698),(-21757574346970227,-19037877553598949),(-15934955416703877,-15069044353181680),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7572S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,5,1,4,0,0] [0],.land 0 7572 3 0,.corner [1,72057594037927936,5,8,5,1,11,4,0] [0]],[0,1,-7,-15512290790235305,2,-5,-10769472921025815]⟩
def localLedger : Ledger := fun key => if key = (0,7572,3,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10769472921025815),(-21757574346970227,-19037877553598949),(-15512290790235305,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7572S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,0,0] [6,0,2,8,0,0,0],.land 0 7572 5 0,.corner [1,72057594037927936,6,9,5,1,11,4,0,1,1,0] [0]],[0,1,-7,-15413209436705333,2,-5,-11340819745880366]⟩
def localLedger : Ledger := fun key => if key = (0,7572,5,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11340819745880366),(-19037877553598949,-16318180760227671),(-15413209436705333,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7572S5O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(33602629322135091,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12109053498092422,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2421810699618486)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,4,8,5,2,6,10,1,11,12,2,0,4,1,1,8,1,0,2,0,3,1,1,10,1,0,0] [0],.land 0 7601 0 0],[0,1,-7,-15032044940371025]⟩
def localLedger : Ledger := fun key => if key = (0,7601,0,0) then some [(63668139768255964,66026219018932111),(33602629322135091,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12109053498092422,-11839963420357035),(-20397725950284588,-19037877553598949),(-15032044940371025,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2421810699618486)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7601S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,12,4,9,2,10,1,2,0,3,1,1,12,1,0,0] [0],.land 0 7601 3 0],[0,1,-5,-12577487306854034]⟩
def localLedger : Ledger := fun key => if key = (0,7601,3,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12577487306854034,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7601S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,12,4,9,2,10,1,2,0,3,1,1,12,1,0,0] [0],.corner [1,72057594037927936,7,4,8,5,2,1,11,12,2,1,4,1,1,5,1,0,0] [0],.land 0 7601 4 0],[0,1,2,-7,-14635350591369663,-5,-12382559265190453]⟩
def localLedger : Ledger := fun key => if key = (0,7601,4,0) then some [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12382559265190453,-11839963420357035),(-20397725950284588,-19037877553598949),(-14635350591369663,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7601S4O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,12,4,9,2,10,1,2,0,3,1,1,12,1,0,0] [0],.land 0 7601 6 0],[0,1,-5,-12291203926893228]⟩
def localLedger : Ledger := fun key => if key = (0,7601,6,0) then some [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12291203926893228,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7601S6O0
namespace FifthStrict.CloudRoute.Crop.P0L7607S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,10,1,0] [0],.land 0 7607 3 0],[0,1,-7,-15354000432260308]⟩
def localLedger : Ledger := fun key => if key = (0,7607,3,0) then some [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15354000432260308,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7607S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7607S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.land 0 7607 5 0,.corner [1,72057594037927936,6,4,9,2,10,1,7,1,5,0] [0]],[0,1,-7,-11096541619788029]⟩
def localLedger : Ledger := fun key => if key = (0,7607,5,0) then some [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11096541619788029),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L7607S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0014 : List (Ledger × CropRoute.Packet × Box) := [(P0L7553S2O0.localLedger,P0L7553S2O0.packet,P0L7553S2O0.box),(P0L7553S4O0.localLedger,P0L7553S4O0.packet,P0L7553S4O0.box),(P0L7561S0O0.localLedger,P0L7561S0O0.packet,P0L7561S0O0.box),(P0L7561S1O0.localLedger,P0L7561S1O0.packet,P0L7561S1O0.box),(P0L7561S2O0.localLedger,P0L7561S2O0.packet,P0L7561S2O0.box),(P0L7561S3O0.localLedger,P0L7561S3O0.packet,P0L7561S3O0.box),(P0L7567S2O0.localLedger,P0L7567S2O0.packet,P0L7567S2O0.box),(P0L7572S0O0.localLedger,P0L7572S0O0.packet,P0L7572S0O0.box),(P0L7572S3O0.localLedger,P0L7572S3O0.packet,P0L7572S3O0.box),(P0L7572S5O0.localLedger,P0L7572S5O0.packet,P0L7572S5O0.box),(P0L7601S0O0.localLedger,P0L7601S0O0.packet,P0L7601S0O0.box),(P0L7601S3O0.localLedger,P0L7601S3O0.packet,P0L7601S3O0.box),(P0L7601S4O0.localLedger,P0L7601S4O0.packet,P0L7601S4O0.box),(P0L7601S6O0.localLedger,P0L7601S6O0.packet,P0L7601S6O0.box),(P0L7607S3O0.localLedger,P0L7607S3O0.packet,P0L7607S3O0.box),(P0L7607S5O0.localLedger,P0L7607S5O0.packet,P0L7607S5O0.box)]
private theorem batchOK_Part0000Block0014 : CropRoute.batchPackets batchRows_Part0000Block0014 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L7553S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7553S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7553S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7553S4O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7561S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7561S1O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7561S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7561S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7561S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7567S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7567S2O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7572S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7572S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7572S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7572S5O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7601S0O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7601S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7601S4O0
namespace FifthStrict.CloudRoute.Crop.P0L7601S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7601S6O0
namespace FifthStrict.CloudRoute.Crop.P0L7607S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7607S3O0
namespace FifthStrict.CloudRoute.Crop.P0L7607S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0014 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0014 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L7607S5O0

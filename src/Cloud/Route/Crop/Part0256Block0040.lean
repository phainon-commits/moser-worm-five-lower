import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L12787S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(160054629139643460,160496768999145237),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,8,2,1,6,0] [0],.land 256 12787 0 0],[0,1,-5,-12808648068527707]⟩
def localLedger : Ledger := fun key => if key = (256,12787,0,0) then some [(66026219018932111,70742377520284405),(160054629139643460,160496768999145237),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12808648068527707,-10763603109415486),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12787S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(160054629139643460,160496768999145237),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,8,1,6,0] [2,9,0,10,0,4,0,1,0,0,0],.corner [1,72057594037927936,5,4,9,8,1,6,0] [0],.corner [1,72057594037927936,5,4,8,2,1,6,0] [0],.corner [1,72057594037927936,5,4,9,2,1,6,0] [0],.corner [1,72057594037927936,5,9,8,1,6,0,0] [0],.corner [1,72057594037927936,6,4,9,8,2,1,6,1,5,0] [0],.corner [1,72057594037927936,8,4,9,8,2,1,11,6,0,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,4,9,8,1,11,6,1,1,0] [0],.corner [1,72057594037927936,7,4,9,8,2,1,11,6,2,1,4,1,1,8,1,0,0] [2,0,10,0,0]],[0,1,2,1,-5,-11839963420357035,-1,67205258644270184,1,3,1,-5,-11839963420357035,-1,67205258644270184,-7,-15203589392049374,-7,-15338134430917068,1,-3,8842797190035550,2,1,-5,-11839963420357035,2,1,-5,-11839963420357035,4,-1,69563337894946331,5,4,-1,69563337894946331,-7,-15203589392049374,-7,-15338134430917068,6,7,-5,-11839963420357035,8,-7,-15338134430917068,-3,8842797190035550,-1,68384298269608258]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L12787S1O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,9,8,2,1,11,6,0,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,7,8,1,6,0,0] [0],.corner [1,72057594037927936,6,4,9,8,1,11,6,1,1,0] [0],.corner [1,72057594037927936,5,4,9,8,1,11,0] [0],.corner [1,72057594037927936,6,4,9,8,1,11,6,2,1,4,1,1,8,1,0,0] [0],.land 256 12787 2 0,.corner [1,72057594037927936,4,4,8,1,11,0] [0],.corner [1,72057594037927936,8,4,9,8,2,1,11,6,0,2,1,5,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,4,8,1,11,6,0] [0]],[0,1,1,2,3,-9,-3229080932824647,-6,-16488161809813376,-6,-16658142859399081,1,-2,160496768999145237,4,-1,67205258644270184,3,-3,12379916066049770,4,-1,68384298269608258,5,6,1,1,7,3,-5,-11832260463554380,-6,-16488161809813376,-6,-16658142859399081,1,-2,160496768999145237,-1,67205258644270184,3,-3,12379916066049770,8,3,-3,12379916066049770,-1,68384298269608258,-9,-3091394723288853,-8,-4710846635310802,-5,-12900917817693274]⟩
def localLedger : Ledger := fun key => if key = (256,12787,2,0) then some [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-12900917817693274,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-4710846635310802,-2719696793371279),(-4305441243766195,-3091394723288853)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12787S2O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,4,9,8,2,1,11,6,0,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,4,9,8,2,1,11,2,0,3,1,1,9,1,0,0] [0],.land 256 12787 3 0,.corner [1,72057594037927936,6,4,9,8,2,1,11,2,1,4,1,1,8,1,0,0] [0]],[0,1,2,3,-9,-3047434546894134,-8,-4766697035297719,-5,-12704674724938500]⟩
def localLedger : Ledger := fun key => if key = (256,12787,3,0) then some [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-12704674724938500,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-4766697035297719,-2719696793371279),(-4305441243766195,-3047434546894134)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12787S3O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,8,2,1,6,0] [0],.land 256 12787 4 0],[0,1,-5,-11975126172949618]⟩
def localLedger : Ledger := fun key => if key = (256,12787,4,0) then some [(70742377520284405,75458536021636699),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-11975126172949618,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12787S4O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,9,8,1,0] [0],.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [2,6,0,5,0,0,0]],[0,1,-1,68384298269608258]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L12793S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,4,7,8,10,1,0] [0],.land 256 12793 2 0,.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [5,0,0]],[0,1,2,-9,-6232504142432296,-7,-15890111814206254,3,-5,-9508715785789328]⟩
def localLedger : Ledger := fun key => if key = (256,12793,2,0) then some [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-6232504142432296,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S2O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [0],.land 256 12793 4 0,.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [5,0,0]],[0,1,-7,-15890111814206254,2,-5,-9508715785789328]⟩
def localLedger : Ledger := fun key => if key = (256,12793,4,0) then some [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S4O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 12793 6 0,.corner [1,72057594037927936,6,4,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-9,-976155579520525]⟩
def localLedger : Ledger := fun key => if key = (256,12793,6,0) then some [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S6O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,4,7,8,10,1,0] [0],.land 256 12793 7 0,.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [5,0,0]],[0,1,2,-9,-3738071277526596,-7,-15890111814206254,3,-5,-9508715785789328]⟩
def localLedger : Ledger := fun key => if key = (256,12793,7,0) then some [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-3738071277526596,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S7O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [0],.land 256 12793 9 0,.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [5,0,0]],[0,1,-7,-15890111814206254,2,-5,-9508715785789328]⟩
def localLedger : Ledger := fun key => if key = (256,12793,9,0) then some [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S9O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 12793 11 0,.corner [1,72057594037927936,7,4,9,8,5,1,11,12,2,1,4,1,1,8,1,0,0] [0]],[0,1,-9,-50017337749546]⟩
def localLedger : Ledger := fun key => if key = (256,12793,11,0) then some [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-50017337749546)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S11O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [0],.land 256 12793 12 0,.corner [4,5984949320972032,7,5,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0,42186156864016640,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,22870111714315520,6,6,4,7,8,2,1,2,2,5,1,1,8,1,0,0,1016376138623744,6,0,7,8,1,6,4,2,1,4,1,1,8,1,0,0] [5,0,0]],[0,1,-7,-15890111814206254,2,-5,-9508715785789328]⟩
def localLedger : Ledger := fun key => if key = (256,12793,12,0) then some [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S12O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 12793 14 0,.corner [1,72057594037927936,6,4,8,5,1,11,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-9,-133960831924031]⟩
def localLedger : Ledger := fun key => if key = (256,12793,14,0) then some [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-2152720621883098,-133960831924031)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12793S14O0
namespace FifthStrict.CloudRoute.Crop.P256L12799S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,4,9,8,2,10,1,6,2,1,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,9,8,2,1,0,0] [0],.land 256 12799 0 0],[0,1,2,-8,-5270401955476987,-5,-12136504919405081]⟩
def localLedger : Ledger := fun key => if key = (256,12799,0,0) then some [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12136504919405081,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5270401955476987,-2719696793371279),(-6458161865649292,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L12799S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12799S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [4,34972026033825024,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,11083865068077312,7,7,8,2,5,1,6,4,2,0,3,1,1,8,1,0,0,4887433182115840,5,7,8,1,6,4,0,21114269753909760,7,2,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0] [5,0,6,0,1,8,0,0,0],.corner [4,34972026033825024,6,5,1,6,4,7,8,2,0,3,1,1,1,1,0,0,11083865068077312,7,7,8,2,5,1,6,4,2,0,3,1,1,8,1,0,0,4887433182115840,5,7,8,1,6,4,0,21114269753909760,7,2,1,6,4,0,7,8,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,9,8,10,1,4,2,1,4,1,1,8,1,0,0] [0]],[0,1,2,-6,-16998104958570491,1,-2,159170349420639905,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L12799S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0040 : List (Ledger × CropRoute.Packet × Box) := [(P256L12787S0O0.localLedger,P256L12787S0O0.packet,P256L12787S0O0.box),(P256L12787S1O0.localLedger,P256L12787S1O0.packet,P256L12787S1O0.box),(P256L12787S2O0.localLedger,P256L12787S2O0.packet,P256L12787S2O0.box),(P256L12787S3O0.localLedger,P256L12787S3O0.packet,P256L12787S3O0.box),(P256L12787S4O0.localLedger,P256L12787S4O0.packet,P256L12787S4O0.box),(P256L12793S0O0.localLedger,P256L12793S0O0.packet,P256L12793S0O0.box),(P256L12793S2O0.localLedger,P256L12793S2O0.packet,P256L12793S2O0.box),(P256L12793S4O0.localLedger,P256L12793S4O0.packet,P256L12793S4O0.box),(P256L12793S6O0.localLedger,P256L12793S6O0.packet,P256L12793S6O0.box),(P256L12793S7O0.localLedger,P256L12793S7O0.packet,P256L12793S7O0.box),(P256L12793S9O0.localLedger,P256L12793S9O0.packet,P256L12793S9O0.box),(P256L12793S11O0.localLedger,P256L12793S11O0.packet,P256L12793S11O0.box),(P256L12793S12O0.localLedger,P256L12793S12O0.packet,P256L12793S12O0.box),(P256L12793S14O0.localLedger,P256L12793S14O0.packet,P256L12793S14O0.box),(P256L12799S0O0.localLedger,P256L12799S0O0.packet,P256L12799S0O0.box),(P256L12799S4O0.localLedger,P256L12799S4O0.packet,P256L12799S4O0.box)]
private theorem batchOK_Part0256Block0040 : CropRoute.batchPackets batchRows_Part0256Block0040 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L12787S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12787S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12787S1O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12787S2O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12787S3O0
namespace FifthStrict.CloudRoute.Crop.P256L12787S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12787S4O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S2O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S4O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S6O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S7O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S9O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S11O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S12O0
namespace FifthStrict.CloudRoute.Crop.P256L12793S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12793S14O0
namespace FifthStrict.CloudRoute.Crop.P256L12799S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12799S0O0
namespace FifthStrict.CloudRoute.Crop.P256L12799S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0040 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0040 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L12799S4O0

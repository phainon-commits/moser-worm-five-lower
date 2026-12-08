import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P894L2584S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(3229080932824645,3498171010560032)]
def packet : CropRoute.Packet := ⟨#[.corner [2,37124218970330368,5,0,2,1,11,4,0,34933375067597568,6,2,1,11,4,12,0,0] [0],.corner [1,72057594037927936,5,0,2,1,11,4,0] [0]],[0,1,-3,8842797190035550,0,1,-3,8842797190035550,-2,387314516923557104]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L2584S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2584S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(3229080932824645,3498171010560032)]
def packet : CropRoute.Packet := ⟨#[.land 894 2584 1 0,.corner [1,72057594037927936,6,0,2,1,11,8,5,0] [0]],[0,1,-7,14305762038543942]⟩
def localLedger : Ledger := fun key => if key = (894,2584,1,0) then some [(9432317002704587,10611356628042660),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,14305762038543942),(2719696793371278,4079545190056917),(3229080932824645,3498171010560032)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2584S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2584S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,37124218970330368,5,0,2,1,11,4,0,34933375067597568,6,2,1,11,4,12,0,0] [10,0,0],.corner [1,72057594037927936,5,0,2,1,11,4,0] [0],.corner [2,37124218970330368,5,0,2,1,11,4,0,34933375067597568,6,2,1,11,4,12,0,0] [0],.corner [1,72057594037927936,6,0,9,2,1,11,8,1,3,0] [6,0,0],.corner [2,36740812346253056,5,0,2,1,11,8,0,35316781691674880,6,2,1,11,4,12,0,0] [0]],[0,1,-3,8842797190035550,2,-1,10611356628042660,2,-9,3767261088295419,0,1,-3,8842797190035550,2,-1,10611356628042660,2,-9,3767261088295419,-2,390851635799571324,0,3,-3,8842797190035550,2,-1,10611356628042660,2,-9,3767261088295419,4,-2,394388754675585544,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L2584S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,10,1,3,4,2,0,3,1,1,9,1,0,0] [0],.land 894 2596 0 0,.corner [3,58501896491030784,6,0,2,10,3,11,4,2,2,5,1,1,3,1,0,0,950528200839936,7,4,0,9,2,10,1,3,2,0,3,1,1,0,1,0,0,12605169346057216,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,9160102586985713,2,-5,10960882390372525]⟩
def localLedger : Ledger := fun key => if key = (894,2596,0,0) then some [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10960882390372525),(8159090380113834,10878787173485113),(9160102586985713,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,10,1,3,4,2,0,3,1,1,9,1,0,0] [0],.land 894 2596 1 0,.corner [3,58501896491030784,6,0,2,10,3,11,4,2,2,5,1,1,3,1,0,0,950528200839936,7,4,0,9,2,10,1,3,2,0,3,1,1,0,1,0,0,12605169346057216,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,9120174032977416,2,-5,10997191491432297]⟩
def localLedger : Ledger := fun key => if key = (894,2596,1,0) then some [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10997191491432297),(5439393586742556,8159090380113834),(9120174032977416,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,10,1,3,11,4,2,0,4,1,1,9,1,0,0] [0],.land 894 2596 2 0,.corner [3,58501896491030784,6,0,2,10,3,11,4,2,2,5,1,1,3,1,0,0,950528200839936,7,4,0,9,2,10,1,3,2,0,3,1,1,0,1,0,0,12605169346057216,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,8997152984980224,2,-5,10888548815749432]⟩
def localLedger : Ledger := fun key => if key = (894,2596,2,0) then some [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10888548815749432),(5439393586742556,10878787173485113),(8997152984980224,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 894 2596 3 0,.corner [1,72057594037927936,7,0,9,10,1,3,8,5,0] [0]],[0,1,-7,16291970530972314]⟩
def localLedger : Ledger := fun key => if key = (894,2596,3,0) then some [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16291970530972314),(2719696793371278,5439393586742556),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S3O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 894 2596 4 0,.corner [1,72057594037927936,7,0,9,2,10,1,3,8,2,0,4,1,1,9,1,0,0] [0],.corner [3,58501896491030784,6,0,2,10,3,11,4,2,2,5,1,1,3,1,0,0,950528200839936,7,4,0,9,2,10,1,3,2,0,3,1,1,0,1,0,0,12605169346057216,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-7,14536243297105837,2,-5,12193294950418253]⟩
def localLedger : Ledger := fun key => if key = (894,2596,4,0) then some [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12193294950418253),(5439393586742556,10878787173485113),(12916323731298582,14536243297105837),(2719696793371278,5439393586742556),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S4O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 894 2596 5 0,.corner [3,58501896491030784,6,0,2,10,3,11,4,2,2,5,1,1,3,1,0,0,950528200839936,7,4,0,9,2,10,1,3,2,0,3,1,1,0,1,0,0,12605169346057216,6,4,0,9,2,1,11,2,0,3,1,1,0,1,0,0] [0]],[0,1,-5,12690656640594362]⟩
def localLedger : Ledger := fun key => if key = (894,2596,5,0) then some [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12690656640594362),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2596S5O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,1,3,11,8,4,2,0,4,1,1,9,1,0,0] [0],.land 894 2625 0 0,.corner [1,72057594037927936,7,0,9,6,1,3,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,10908687472131151,2,-5,9795961134630542]⟩
def localLedger : Ledger := fun key => if key = (894,2625,0,0) then some [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9795961134630542),(8159090380113834,10878787173485113),(10908687472131151,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2625S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,3,11,4,2,0,3,1,1,9,1,0,0] [0],.land 894 2625 1 0],[0,1,-7,10507219307524776,0,-5,9850271663832869]⟩
def localLedger : Ledger := fun key => if key = (894,2625,1,0) then some [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9850271663832869),(5439393586742556,8159090380113834),(10507219307524776,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2625S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32028468065591040,6,0,2,1,3,11,4,0,40029125972336896,6,1,11,4,0,9,6,0] [0],.corner [1,72057594037927936,7,0,9,6,1,3,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,11,4,2,0,3,1,1,2,1,0,0] [0],.corner [2,34558159449993728,6,0,2,1,3,11,4,0,37499434587934208,6,1,11,4,0,9,6,0] [0],.corner [1,72057594037927936,7,0,9,6,1,3,11,4,2,0,3,1,1,9,1,0,0] [2,6,0,12,9,10,0,0,0,0,0]],[0,1,-5,10763603109415485,2,-8,4079545190056917,2,-1,11790396253380733,3,1,-5,10763603109415485,2,-8,4079545190056917,2,-1,11790396253380733,-6,8159090380113834,4,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L2625S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 2625 3 0,.corner [1,72057594037927936,8,0,9,2,1,3,11,8,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,16358627408337100]⟩
def localLedger : Ledger := fun key => if key = (894,2625,3,0) then some [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16358627408337100),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2625S3O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,1,11,8,0] [0],.corner [1,72057594037927936,8,0,9,2,1,3,11,8,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,3,11,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,1,3,11,8,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,11,8,0] [0],.corner [1,72057594037927936,7,0,9,2,1,3,11,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,3,11,8,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,15069044353181679,2,-8,4079545190056917,2,-1,11790396253380733,3,4,-7,15069044353181679,2,-8,4079545190056917,2,-1,11790396253380733,-6,8159090380113834,5,3,6,-7,15069044353181679,2,-8,4079545190056917,2,-1,11790396253380733,-6,8159090380113834,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L2625S4O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 2625 5 0,.corner [1,72057594037927936,8,0,9,6,1,3,11,8,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-5,11774361466168965]⟩
def localLedger : Ledger := fun key => if key = (894,2625,5,0) then some [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11774361466168965),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L2625S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(5439393586742556,6119317785085375),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3196 0 0,.corner [1,72057594037927936,8,0,2,10,1,3,11,8,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0]],[0,1,-7,16435368745987493,2,-5,11979747947031211]⟩
def localLedger : Ledger := fun key => if key = (894,3196,0,0) then some [(4716158501352293,7074237752028440),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,11979747947031211),(10878787173485113,13598483966856391),(12916323731298582,16435368745987493),(5439393586742556,6119317785085375),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3196S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0894Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P894L2584S0O0.localLedger,P894L2584S0O0.packet,P894L2584S0O0.box),(P894L2584S1O0.localLedger,P894L2584S1O0.packet,P894L2584S1O0.box),(P894L2584S2O0.localLedger,P894L2584S2O0.packet,P894L2584S2O0.box),(P894L2596S0O0.localLedger,P894L2596S0O0.packet,P894L2596S0O0.box),(P894L2596S1O0.localLedger,P894L2596S1O0.packet,P894L2596S1O0.box),(P894L2596S2O0.localLedger,P894L2596S2O0.packet,P894L2596S2O0.box),(P894L2596S3O0.localLedger,P894L2596S3O0.packet,P894L2596S3O0.box),(P894L2596S4O0.localLedger,P894L2596S4O0.packet,P894L2596S4O0.box),(P894L2596S5O0.localLedger,P894L2596S5O0.packet,P894L2596S5O0.box),(P894L2625S0O0.localLedger,P894L2625S0O0.packet,P894L2625S0O0.box),(P894L2625S1O0.localLedger,P894L2625S1O0.packet,P894L2625S1O0.box),(P894L2625S2O0.localLedger,P894L2625S2O0.packet,P894L2625S2O0.box),(P894L2625S3O0.localLedger,P894L2625S3O0.packet,P894L2625S3O0.box),(P894L2625S4O0.localLedger,P894L2625S4O0.packet,P894L2625S4O0.box),(P894L2625S5O0.localLedger,P894L2625S5O0.packet,P894L2625S5O0.box),(P894L3196S0O0.localLedger,P894L3196S0O0.packet,P894L3196S0O0.box)]
private theorem batchOK_Part0894Block0002 : CropRoute.batchPackets batchRows_Part0894Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P894L2584S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2584S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2584S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2584S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2584S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2584S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S3O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S4O0
namespace FifthStrict.CloudRoute.Crop.P894L2596S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2596S5O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S0O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S1O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S2O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S3O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S4O0
namespace FifthStrict.CloudRoute.Crop.P894L2625S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L2625S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S0O0

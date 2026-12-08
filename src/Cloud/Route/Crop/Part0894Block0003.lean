import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P894L3196S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,11,8,4,0] [2,10,0,5,6,0,0,0,0],.corner [1,72057594037927936,7,0,10,1,11,8,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0],.corner [1,72057594037927936,5,0,10,11,8,4,0] [0]],[0,1,2,-8,6799241983428195,3,-6,19037877553598947,-2,378471719733521554]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3196S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3196 2 0,.corner [1,72057594037927936,5,0,10,11,8,5,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0]],[0,1,-7,15609201769032855,2,-5,12091845063772254]⟩
def localLedger : Ledger := fun key => if key = (894,3196,2,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12091845063772254),(10878787173485113,16318180760227669),(12916323731298582,15609201769032855),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3196S2O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,11,8,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0],.corner [1,72057594037927936,5,0,10,11,8,12,0] [0]],[0,1,-8,6799241983428195,2,1,-8,6799241983428195,-6,13598483966856391,0,1,-8,6799241983428195,2,1,-8,6799241983428195,-6,13598483966856391,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3196S3O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,10,1,11,8,4,12,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0],.corner [1,72057594037927936,5,0,10,11,8,4,0] [0],.corner [1,72057594037927936,6,0,10,11,7,8,4,1,1,0] [0]],[0,1,-8,6799241983428195,2,-6,19037877553598947,0,1,-8,6799241983428195,3,-6,19037877553598947,-2,385545957485549994]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3196S4O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,11,8,12,0] [0],.corner [1,72057594037927936,6,4,0,2,10,1,11,0] [0],.corner [1,72057594037927936,6,0,10,11,7,8,4,1,1,0] [0]],[0,1,-8,6799241983428195,2,-6,19037877553598947,0,1,-8,6799241983428195,2,-6,19037877553598947,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3196S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 0 0,.corner [1,72057594037927936,7,0,9,10,3,11,8,5,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,0,1,3,4,5,0] [0]],[0,1,-7,16201101581434845,2,-5,12120512456984303]⟩
def localLedger : Ledger := fun key => if key = (894,3461,0,0) then some [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12120512456984303),(8159090380113834,10878787173485113),(12916323731298582,16201101581434845),(5439393586742556,6799241983428195),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S0O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,41265575861442304,5,0,2,3,11,4,0,30792018176485632,7,4,5,0,9,10,1,11,0] [10,0,6,0,0],.corner [4,39464787377129728,6,4,0,2,10,3,11,2,0,2,1,1,0,1,0,0,30873145275379456,6,0,2,1,3,11,4,2,2,5,1,1,3,1,0,0,1300739212601600,7,4,0,9,2,10,3,11,2,0,3,1,1,0,1,0,0,418922172817152,5,0,2,3,11,4,0] [0],.corner [1,72057594037927936,5,0,10,3,8,5,0] [0],.corner [1,72057594037927936,9,0,9,2,10,3,11,4,8,5,2,2,5,1,1,10,1,0,2,0,3,1,1,4,1,0,0] [0],.corner [1,72057594037927936,5,0,1,3,4,5,0] [0],.corner [1,72057594037927936,5,0,10,11,8,5,0] [0]],[0,1,-8,6119317785085375,2,-7,15069044353181679,3,4,-5,10763603109415485,1,-8,5779355685913965,1,-8,6119317785085375,5,-7,15069044353181679,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3461S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 2 0,.corner [1,72057594037927936,7,0,9,10,3,11,8,5,2,1,5,1,1,10,1,0,0] [0]],[0,1,-7,17087886288797949]⟩
def localLedger : Ledger := fun key => if key = (894,3461,2,0) then some [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17087886288797949),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S2O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,10,3,11,4,2,0,4,1,1,6,1,0,0] [0],.land 894 3461 3 0,.corner [1,72057594037927936,7,0,9,6,10,3,11,4,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,9659151145438250,2,-5,10125105092101049]⟩
def localLedger : Ledger := fun key => if key = (894,3461,3,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(5439393586742556,10878787173485113),(9659151145438250,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S3O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 4 0,.corner [1,72057594037927936,5,0,10,11,8,5,0] [0]],[0,1,-7,16118242554050632]⟩
def localLedger : Ledger := fun key => if key = (894,3461,4,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,16118242554050632),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S4O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 5 0,.corner [1,72057594037927936,5,0,6,10,11,4,0] [0]],[0,1,-5,11381341333887596]⟩
def localLedger : Ledger := fun key => if key = (894,3461,5,0) then some [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,11381341333887596),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,10,3,11,8,4,2,0,4,1,1,6,1,0,0] [0],.land 894 3461 6 0,.corner [1,72057594037927936,5,0,6,10,11,4,0] [0]],[0,1,-7,8997312232263047,2,-5,10685852965448562]⟩
def localLedger : Ledger := fun key => if key = (894,3461,6,0) then some [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10685852965448562),(10878787173485113,16318180760227669),(8997312232263047,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S6O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,3,8,4,5,1,4,0] [0],.corner [1,72057594037927936,9,0,9,2,6,1,3,8,4,5,1,6,0] [0],.corner [4,39464787377129728,6,4,0,2,10,3,11,2,0,2,1,1,0,1,0,0,30873145275379456,6,0,2,1,3,11,4,2,2,5,1,1,3,1,0,0,1300739212601600,7,4,0,9,2,10,3,11,2,0,3,1,1,0,1,0,0,418922172817152,5,0,2,3,11,4,0] [0],.corner [1,72057594037927936,8,0,9,10,1,3,8,4,5,2,2,5,1,1,1,1,0,2,2,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,4,0,3,8,4,0] [0],.corner [1,72057594037927936,6,0,9,10,3,8,4,1,4,0] [0],.corner [4,47542632805223936,5,0,2,3,11,4,0,10338838904099072,6,8,4,0,6,1,3,0,11915590022813696,6,8,4,0,9,1,3,0,2260532305791232,6,8,4,0,9,6,3,0] [0],.corner [1,72057594037927936,5,0,1,3,8,5,0] [0]],[0,1,-9,2152720621883097,2,-8,5779355685913965,2,-8,6119317785085375,2,-1,5895198126690366,3,-7,15069044353181679,2,-1,7074237752028440,2,-8,6799241983428195,4,-6,19037877553598947,5,6,-9,2152720621883097,2,-8,5779355685913965,2,-8,6119317785085375,2,-1,5895198126690366,7,-7,15069044353181679,2,-1,7074237752028440,2,-8,6799241983428195,4,-6,19037877553598947,-2,371397481981493114]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L3461S9O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 10 0,.corner [1,72057594037927936,7,0,9,10,1,3,8,4,2,1,5,1,1,10,1,0,0] [0]],[0,1,-5,11904496039849582]⟩
def localLedger : Ledger := fun key => if key = (894,3461,10,0) then some [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,11904496039849582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S10O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,10,3,11,8,4,2,0,4,1,1,6,1,0,0] [0],.land 894 3461 11 0,.corner [1,72057594037927936,7,0,9,6,10,3,11,4,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,9763742022608362,2,-5,10125105092101049]⟩
def localLedger : Ledger := fun key => if key = (894,3461,11,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10125105092101049),(10878787173485113,16318180760227669),(9763742022608362,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S11O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 12 0,.corner [1,72057594037927936,7,0,9,10,3,11,8,5,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,0,1,3,8,5,0] [0],.corner [4,39464787377129728,6,4,0,2,10,3,11,2,0,2,1,1,0,1,0,0,30873145275379456,6,0,2,1,3,11,4,2,2,5,1,1,3,1,0,0,1300739212601600,7,4,0,9,2,10,3,11,2,0,3,1,1,0,1,0,0,418922172817152,5,0,2,3,11,4,0] [0],.corner [1,72057594037927936,5,0,1,3,11,8,0] [0]],[0,1,2,3,-8,6799241983428195,3,-1,7074237752028440,-6,13598483966856391,1,4,3,-8,6799241983428195,3,-1,7074237752028440,-6,13598483966856391,-2,385545957485549994,-7,16349484020229627]⟩
def localLedger : Ledger := fun key => if key = (894,3461,12,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,16349484020229627),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S12O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0894Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P894L3196S1O0.localLedger,P894L3196S1O0.packet,P894L3196S1O0.box),(P894L3196S2O0.localLedger,P894L3196S2O0.packet,P894L3196S2O0.box),(P894L3196S3O0.localLedger,P894L3196S3O0.packet,P894L3196S3O0.box),(P894L3196S4O0.localLedger,P894L3196S4O0.packet,P894L3196S4O0.box),(P894L3196S5O0.localLedger,P894L3196S5O0.packet,P894L3196S5O0.box),(P894L3461S0O0.localLedger,P894L3461S0O0.packet,P894L3461S0O0.box),(P894L3461S1O0.localLedger,P894L3461S1O0.packet,P894L3461S1O0.box),(P894L3461S2O0.localLedger,P894L3461S2O0.packet,P894L3461S2O0.box),(P894L3461S3O0.localLedger,P894L3461S3O0.packet,P894L3461S3O0.box),(P894L3461S4O0.localLedger,P894L3461S4O0.packet,P894L3461S4O0.box),(P894L3461S5O0.localLedger,P894L3461S5O0.packet,P894L3461S5O0.box),(P894L3461S6O0.localLedger,P894L3461S6O0.packet,P894L3461S6O0.box),(P894L3461S9O0.localLedger,P894L3461S9O0.packet,P894L3461S9O0.box),(P894L3461S10O0.localLedger,P894L3461S10O0.packet,P894L3461S10O0.box),(P894L3461S11O0.localLedger,P894L3461S11O0.packet,P894L3461S11O0.box),(P894L3461S12O0.localLedger,P894L3461S12O0.packet,P894L3461S12O0.box)]
private theorem batchOK_Part0894Block0003 : CropRoute.batchPackets batchRows_Part0894Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P894L3196S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S2O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S3O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S4O0
namespace FifthStrict.CloudRoute.Crop.P894L3196S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3196S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S0O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S2O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S3O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S4O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S5O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S6O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S9O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S10O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S11O0
namespace FifthStrict.CloudRoute.Crop.P894L3461S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S12O0

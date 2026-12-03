import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P513L6859S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2719696793371279,-2379734694199870),(-538180155470775,-269090077735388)]
def packet : CropRoute.Packet := ⟨#[.land 513 6859 1 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,0] [0]],[0,1,-7,-3467825756270810]⟩
def localLedger : Ledger := fun key => if key = (513,6859,1,0) then some [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3467825756270810),(-2719696793371279,-2379734694199870),(-538180155470775,-269090077735388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6859S1O0
namespace FifthStrict.CloudRoute.Crop.P513L6860S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-1699810495857050,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2379734694199870,-2039772595028460),(-538180155470775,-269090077735388)]
def packet : CropRoute.Packet := ⟨#[.land 513 6860 0 0,.corner [1,72057594037927936,7,0,2,7,10,1,5,12,0] [0]],[0,1,-7,-3601801720289589]⟩
def localLedger : Ledger := fun key => if key = (513,6860,0,0) then some [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-1699810495857050,-1359848396685640),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3601801720289589),(-2379734694199870,-2039772595028460),(-538180155470775,-269090077735388)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6860S0O0
namespace FifthStrict.CloudRoute.Crop.P513L6862S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6862 0 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,0] [0]],[0,1,-7,-3445549151073984]⟩
def localLedger : Ledger := fun key => if key = (513,6862,0,0) then some [(60720540704910780,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3445549151073984),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6862S0O0
namespace FifthStrict.CloudRoute.Crop.P513L6865S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 6865 1 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-2566741939946819]⟩
def localLedger : Ledger := fun key => if key = (513,6865,1,0) then some [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2566741939946819),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6865S1O0
namespace FifthStrict.CloudRoute.Crop.P513L6870S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 6870 0 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,0] [0]],[0,1,-7,-3300428759561299]⟩
def localLedger : Ledger := fun key => if key = (513,6870,0,0) then some [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3300428759561299),(-2209753644614165,-2039772595028460),(-1076360310941549,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6870S0O0
namespace FifthStrict.CloudRoute.Crop.P513L6870S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 6870 1 0,.corner [1,72057594037927936,6,0,2,10,1,5,12,0] [0]],[0,1,-7,-3631969352609508]⟩
def localLedger : Ledger := fun key => if key = (513,6870,1,0) then some [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3631969352609508),(-2209753644614165,-2039772595028460),(-1076360310941549,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6870S1O0
namespace FifthStrict.CloudRoute.Crop.P513L6870S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 6870 2 0,.corner [1,72057594037927936,7,0,9,2,1,8,5,12,1,6,0] [0]],[0,1,-7,-3289571121291664]⟩
def localLedger : Ledger := fun key => if key = (513,6870,2,0) then some [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3289571121291664),(-2719696793371279,-2039772595028460),(-1076360310941549,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6870S2O0
namespace FifthStrict.CloudRoute.Crop.P513L6878S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6878 0 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,0] [0]],[0,1,-7,-3534203050170728]⟩
def localLedger : Ledger := fun key => if key = (513,6878,0,0) then some [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3534203050170728),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6878S0O0
namespace FifthStrict.CloudRoute.Crop.P513L6879S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6879 2 0,.corner [1,72057594037927936,8,0,9,2,10,1,8,5,12,1,5,0] [0]],[0,1,-7,-3320698560764169]⟩
def localLedger : Ledger := fun key => if key = (513,6879,2,0) then some [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3320698560764169),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6879S2O0
namespace FifthStrict.CloudRoute.Crop.P513L6880S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6880 1 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,1,4,0] [0]],[0,1,-7,-3366378751928573]⟩
def localLedger : Ledger := fun key => if key = (513,6880,1,0) then some [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3366378751928573),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6880S1O0
namespace FifthStrict.CloudRoute.Crop.P513L6882S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6882 0 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-3745897452815055]⟩
def localLedger : Ledger := fun key => if key = (513,6882,0,0) then some [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3745897452815055),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6882S0O0
namespace FifthStrict.CloudRoute.Crop.P513L6882S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6882 1 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-3727130052447876]⟩
def localLedger : Ledger := fun key => if key = (513,6882,1,0) then some [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3727130052447876),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6882S1O0
namespace FifthStrict.CloudRoute.Crop.P513L6882S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6882 2 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-3702731351106634]⟩
def localLedger : Ledger := fun key => if key = (513,6882,2,0) then some [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3702731351106634),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6882S2O0
namespace FifthStrict.CloudRoute.Crop.P513L6882S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6882 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,-3683963950739455]⟩
def localLedger : Ledger := fun key => if key = (513,6882,3,0) then some [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3094979016512442,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3683963950739455),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6882S3O0
namespace FifthStrict.CloudRoute.Crop.P513L6882S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.land 513 6882 5 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,0] [0]],[0,1,-7,-3305340205170925]⟩
def localLedger : Ledger := fun key => if key = (513,6882,5,0) then some [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3305340205170925),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6882S5O0
namespace FifthStrict.CloudRoute.Crop.P513L6884S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 6884 0 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,12,0] [0]],[0,1,-7,-3530995046084159]⟩
def localLedger : Ledger := fun key => if key = (513,6884,0,0) then some [(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(2210699297508887,2652839157010665),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3530995046084159),(-2039772595028460,-1359848396685640),(-538180155470775,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P513L6884S0O0

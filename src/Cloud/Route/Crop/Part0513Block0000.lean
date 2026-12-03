import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P513L635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 513 635 0 0,.corner [1,72057594037927936,5,9,2,1,5,12,0] [0]],[0,1,2,-7,-5816222377643602,-5,-8168804104078118]⟩
def localLedger : Ledger := fun key => if key = (513,635,0,0) then some [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8168804104078118,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-5816222377643602),(-5779355685913967,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L635S0O0
namespace FifthStrict.CloudRoute.Crop.P513L760S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-5779355685913967,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,6,2,7,1,11,4,12,0,1,3,0] [0],.land 513 760 0 0],[0,1,-7,-5974778628140600]⟩
def localLedger : Ledger := fun key => if key = (513,760,0,0) then some [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-12238635570170754,-10878787173485114),(-5974778628140600,-4305441243766195),(-5779355685913967,-5439393586742557),(-1076360310941549,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L760S0O0
namespace FifthStrict.CloudRoute.Crop.P513L760S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32004178622062336,5,9,2,1,4,12,0,40053415415865600,6,5,9,6,2,7,1,0] [0],.land 513 760 2 0,.corner [1,72057594037927936,7,9,2,1,8,5,4,12,1,1,0] [0]],[0,1,2,-7,-3074477761936569,-5,-3750414743385293]⟩
def localLedger : Ledger := fun key => if key = (513,760,2,0) then some [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-3750414743385293,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-3074477761936569),(-6799241983428197,-5439393586742557),(-1076360310941549,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L760S2O0
namespace FifthStrict.CloudRoute.Crop.P513L781S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,6,2,1,5,0,1,3,0] [2,0,0],.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.corner [1,72057594037927936,6,9,6,2,1,8,5,0] [0],.corner [3,25772208662048512,7,6,2,1,8,5,0,9,0,26473625181187072,5,9,2,1,4,12,0,19811760194692352,6,6,2,1,5,0,9,0] [2,0,6,5,0,1,9,0,10,0,0,0,0]],[0,1,1,2,3,-6,-17678029156913310,-1,63078619955586927,-9,-1076360310941549,1,-3,5305678314021330,-2,337794852659358022]⟩
def localLedger : Ledger := fun key => none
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
end FifthStrict.CloudRoute.Crop.P513L781S0O0
namespace FifthStrict.CloudRoute.Crop.P513L781S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 513 781 3 0],[0,1,-5,-3937719812175602]⟩
def localLedger : Ledger := fun key => if key = (513,781,3,0) then some [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-3937719812175602,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L781S3O0
namespace FifthStrict.CloudRoute.Crop.P513L789S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,5,12,0,1,3,0] [0],.land 513 789 1 0],[0,1,-5,-3993096793769690]⟩
def localLedger : Ledger := fun key => if key = (513,789,1,0) then some [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3993096793769690,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L789S1O0
namespace FifthStrict.CloudRoute.Crop.P513L789S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,1,8,5,4,12,0,2,2,6,1,1,8,1,0,0] [0],.land 513 789 2 0],[0,1,-5,-3611924371100038]⟩
def localLedger : Ledger := fun key => if key = (513,789,2,0) then some [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3611924371100038,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L789S2O0
namespace FifthStrict.CloudRoute.Crop.P513L806S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,12,0,9,2,0] [0],.land 513 806 0 0,.corner [1,72057594037927936,7,9,6,2,1,8,5,0,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,-7,-2182331249001102,-5,-3926419019702634]⟩
def localLedger : Ledger := fun key => if key = (513,806,0,0) then some [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3926419019702634,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2182331249001102),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L806S0O0
namespace FifthStrict.CloudRoute.Crop.P513L806S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,12,0,9,2,0] [0],.land 513 806 1 0,.corner [1,72057594037927936,7,9,2,1,8,5,12,0,1,1,0] [0]],[0,1,2,-7,-1314373749808228,-5,-4151505326198910]⟩
def localLedger : Ledger := fun key => if key = (513,806,1,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4151505326198910,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1314373749808228),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L806S1O0
namespace FifthStrict.CloudRoute.Crop.P513L809S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,12,0,9,2,0] [0],.land 513 809 0 0],[0,1,-5,-3459113993151625]⟩
def localLedger : Ledger := fun key => if key = (513,809,0,0) then some [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3459113993151625,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L809S0O0
namespace FifthStrict.CloudRoute.Crop.P513L809S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,12,0,9,2,0] [0],.land 513 809 1 0,.corner [1,72057594037927936,8,9,2,1,8,5,4,12,0,1,1,0] [0]],[0,1,2,-7,-1537616102473073,-5,-3404716994836453]⟩
def localLedger : Ledger := fun key => if key = (513,809,1,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3404716994836453,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1537616102473073),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L809S1O0
namespace FifthStrict.CloudRoute.Crop.P513L814S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,5,12,0] [0],.land 513 814 2 0,.corner [2,28933933255631104,5,9,2,1,4,12,0,43123660782296832,6,2,1,3,4,12,9,0] [0]],[0,1,2,-7,-2170565685046589,-5,-3519840530527089]⟩
def localLedger : Ledger := fun key => if key = (513,814,2,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-3519840530527089,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2170565685046589),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L814S2O0
namespace FifthStrict.CloudRoute.Crop.P513L814S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 814 3 0,.corner [1,72057594037927936,6,9,2,1,8,5,12,0] [0]],[0,1,-7,-854610991625169]⟩
def localLedger : Ledger := fun key => if key = (513,814,3,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-854610991625169),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L814S3O0
namespace FifthStrict.CloudRoute.Crop.P513L923S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 513 923 2 0,.corner [1,72057594037927936,7,9,2,1,8,5,12,0,1,1,0] [0]],[0,1,-7,-417542052108415]⟩
def localLedger : Ledger := fun key => if key = (513,923,2,0) then some [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,-417542052108415),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L923S2O0
namespace FifthStrict.CloudRoute.Crop.P513L972S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,1,11,5,4,2,2,5,1,1,1,1,0,0] [0],.land 513 972 0 0,.corner [1,72057594037927936,6,9,2,1,11,5,4,1,1,0] [0]],[0,1,2,-7,-1255352095107701,-5,-1596157133021367]⟩
def localLedger : Ledger := fun key => if key = (513,972,0,0) then some [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-1596157133021367,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1255352095107701),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L972S0O0
namespace FifthStrict.CloudRoute.Crop.P513L972S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,6,2,7,1,11,4,2,0,3,1,1,6,1,0,0] [0],.land 513 972 2 0],[0,1,-7,-8132458974221328]⟩
def localLedger : Ledger := fun key => if key = (513,972,2,0) then some [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8132458974221328,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P513L972S2O0

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0691
def c32152 : Cut := ⟨32152,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4747193206319472),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f32152 : AnnotatedLeaf := [⟨⟨35196853256752903,[2, 1, 7, 4, 9]⟩,.terminal⟩,⟨⟨15704802164310042,[5, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨21155938616864990,[4, 0, 5, 1, 11]⟩,.terminal⟩]
def t32152 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done)
def c32277 : Cut := ⟨32277,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(1359848396685639,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32277 : AnnotatedLeaf := [⟨⟨15016197962232609,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨29049391486804171,[2, 5, 10, 1, 7, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27992004588891155,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t32277 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)
def c32551 : Cut := ⟨32551,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,7730264469067050),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32551 : AnnotatedLeaf := [⟨⟨20892733843122650,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33998006276931547,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17166853917873737,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32551 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done)
def c32979 : Cut := ⟨32979,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f32979 : AnnotatedLeaf := [⟨⟨19115444310989045,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18803155561512732,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34138994165426157,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32979 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done) .done)
def c32998 : Cut := ⟨32998,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32998 : AnnotatedLeaf := [⟨⟨6383827539870140,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26877788676806593,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨38795977821251201,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32998 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c33230 : Cut := ⟨33230,[(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f33230 : AnnotatedLeaf := [⟨⟨19585539839926767,[0, 6, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12070689458565875,[0, 9, 6, 7, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40401364739435292,[0, 9, 2, 10, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33230 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)
def c33357 : Cut := ⟨33357,[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]⟩
def f33357 : AnnotatedLeaf := [⟨⟨23511251974631888,[0, 9, 6, 2, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨29142349674223176,[0, 7, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19403992389072870,[0, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33357 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def c33385 : Cut := ⟨33385,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33385 : AnnotatedLeaf := [⟨⟨37786104331752508,[9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26335712006938218,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7935777699237208,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33385 : CornerProof.Search := (.branch (1,1) (.branch (0,0) .done .done) (.branch (1,3) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c32152,c32277,c32551,c32979,c32998,c33230,c33357,c33385]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32152,t32152,c32152.box),(f32277,t32277,c32277.box),(f32551,t32551,c32551.box),(f32979,t32979,c32979.box),(f32998,t32998,c32998.box),(f33230,t33230,c33230.box),(f33357,t33357,c33357.box),(f33385,t33385,c33385.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32152 : FifthStrict.CornerKernel.rawCheck f32152 t32152 c32152.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32152 : StrictCut c32152 := physical c32152 f32152 t32152 check32152
theorem check32277 : FifthStrict.CornerKernel.rawCheck f32277 t32277 c32277.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32277 : StrictCut c32277 := physical c32277 f32277 t32277 check32277
theorem check32551 : FifthStrict.CornerKernel.rawCheck f32551 t32551 c32551.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32551 : StrictCut c32551 := physical c32551 f32551 t32551 check32551
theorem check32979 : FifthStrict.CornerKernel.rawCheck f32979 t32979 c32979.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32979 : StrictCut c32979 := physical c32979 f32979 t32979 check32979
theorem check32998 : FifthStrict.CornerKernel.rawCheck f32998 t32998 c32998.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32998 : StrictCut c32998 := physical c32998 f32998 t32998 check32998
theorem check33230 : FifthStrict.CornerKernel.rawCheck f33230 t33230 c33230.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33230 : StrictCut c33230 := physical c33230 f33230 t33230 check33230
theorem check33357 : FifthStrict.CornerKernel.rawCheck f33357 t33357 c33357.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33357 : StrictCut c33357 := physical c33357 f33357 t33357 check33357
theorem check33385 : FifthStrict.CornerKernel.rawCheck f33385 t33385 c33385.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33385 : StrictCut c33385 := physical c33385 f33385 t33385 check33385
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32152
  · exact area32277
  · exact area32551
  · exact area32979
  · exact area32998
  · exact area33230
  · exact area33357
  · exact area33385
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0691

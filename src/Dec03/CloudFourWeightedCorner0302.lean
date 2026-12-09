import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0302
def c34826 : Cut := ⟨34826,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16269691043471728,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34826 : AnnotatedLeaf := [⟨⟨50443680700018344,[0, 5, 6, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8480735015542438,[0, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨13133178322367153,[0, 9, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34826 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c34829 : Cut := ⟨34829,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8850577030067972),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34829 : AnnotatedLeaf := [⟨⟨4851198111134868,[0, 5, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36441627729401401,[0, 5, 6, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30764768197391665,[9, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t34829 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c34978 : Cut := ⟨34978,[(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(10225422953944710,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,13185413809033969),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f34978 : AnnotatedLeaf := [⟨⟨2885467810471322,[8, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨53415386246400724,[9, 10, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15756739981055888,[8, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t34978 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c35015 : Cut := ⟨35015,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-5516346593575438,-5381801554707744),(-8159090380113836,-6799241983428197),(-6458161865649292,-6323616826781599),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35015 : AnnotatedLeaf := [⟨⟨29934219326085987,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨23434136946298815,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18689237765543133,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩]
def t35015 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c35024 : Cut := ⟨35024,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-16606468782454612,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f35024 : AnnotatedLeaf := [⟨⟨24879393948189714,[4, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25546954810792281,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21631245278945940,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t35024 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c2459 : Cut := ⟨2459,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-16809661109578404,-8689578747709030),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2459 : AnnotatedLeaf := [⟨⟨14738017833747355,[0, 8, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15283248969455160,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13773450267305066,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28262876967420353,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2459 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def c2518 : Cut := ⟨2518,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f2518 : AnnotatedLeaf := [⟨⟨30546533054878922,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨626741316443990,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14311275381236565,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26573044285368457,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t2518 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c2613 : Cut := ⟨2613,[(11790396253380733,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(10763603109415485,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2613 : AnnotatedLeaf := [⟨⟨16314735902829498,[4, 12, 9, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5430852095718082,[9, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8914810826718044,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41397195212662309,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t2613 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c34826,c34829,c34978,c35015,c35024,c2459,c2518,c2613]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34826,t34826,c34826.box),(f34829,t34829,c34829.box),(f34978,t34978,c34978.box),(f35015,t35015,c35015.box),(f35024,t35024,c35024.box),(f2459,t2459,c2459.box),(f2518,t2518,c2518.box),(f2613,t2613,c2613.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34826 : FifthStrict.CornerKernel.rawCheck f34826 t34826 c34826.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34826 : StrictCut c34826 := physical c34826 f34826 t34826 check34826
theorem check34829 : FifthStrict.CornerKernel.rawCheck f34829 t34829 c34829.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34829 : StrictCut c34829 := physical c34829 f34829 t34829 check34829
theorem check34978 : FifthStrict.CornerKernel.rawCheck f34978 t34978 c34978.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34978 : StrictCut c34978 := physical c34978 f34978 t34978 check34978
theorem check35015 : FifthStrict.CornerKernel.rawCheck f35015 t35015 c35015.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35015 : StrictCut c35015 := physical c35015 f35015 t35015 check35015
theorem check35024 : FifthStrict.CornerKernel.rawCheck f35024 t35024 c35024.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35024 : StrictCut c35024 := physical c35024 f35024 t35024 check35024
theorem check2459 : FifthStrict.CornerKernel.rawCheck f2459 t2459 c2459.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2459 : StrictCut c2459 := physical c2459 f2459 t2459 check2459
theorem check2518 : FifthStrict.CornerKernel.rawCheck f2518 t2518 c2518.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2518 : StrictCut c2518 := physical c2518 f2518 t2518 check2518
theorem check2613 : FifthStrict.CornerKernel.rawCheck f2613 t2613 c2613.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2613 : StrictCut c2613 := physical c2613 f2613 t2613 check2613
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34826
  · exact area34829
  · exact area34978
  · exact area35015
  · exact area35024
  · exact area2459
  · exact area2518
  · exact area2613
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0302

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0240
def c17892 : Cut := ⟨17892,[(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f17892 : AnnotatedLeaf := [⟨⟨14682923591414254,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨57374670446513681,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17892 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c18021 : Cut := ⟨18021,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f18021 : AnnotatedLeaf := [⟨⟨34093232188892520,[4, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37964361849035415,[4, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18021 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c18189 : Cut := ⟨18189,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18189 : AnnotatedLeaf := [⟨⟨53333541934055753,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18724052103872182,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18189 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c18430 : Cut := ⟨18430,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f18430 : AnnotatedLeaf := [⟨⟨55137788068003759,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16919805969924176,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18430 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c18436 : Cut := ⟨18436,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4491160324911728),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18436 : AnnotatedLeaf := [⟨⟨30455273120836203,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41602320917091732,[2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t18436 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c18529 : Cut := ⟨18529,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18529 : AnnotatedLeaf := [⟨⟨37293667561956110,[0, 6, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34763926475971825,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18529 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c18630 : Cut := ⟨18630,[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f18630 : AnnotatedLeaf := [⟨⟨16916881512470147,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨55140712525457788,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18630 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c18884 : Cut := ⟨18884,[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f18884 : AnnotatedLeaf := [⟨⟨16555537322067099,[8, 0, 6, 12, 1, 9, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55502056715860836,[0, 6, 12, 1, 9, 7, 8, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t18884 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c17892,c18021,c18189,c18430,c18436,c18529,c18630,c18884]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17892,t17892,c17892.box),(f18021,t18021,c18021.box),(f18189,t18189,c18189.box),(f18430,t18430,c18430.box),(f18436,t18436,c18436.box),(f18529,t18529,c18529.box),(f18630,t18630,c18630.box),(f18884,t18884,c18884.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17892 : FifthStrict.CornerKernel.rawCheck f17892 t17892 c17892.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17892 : StrictCut c17892 := physical c17892 f17892 t17892 check17892
theorem check18021 : FifthStrict.CornerKernel.rawCheck f18021 t18021 c18021.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18021 : StrictCut c18021 := physical c18021 f18021 t18021 check18021
theorem check18189 : FifthStrict.CornerKernel.rawCheck f18189 t18189 c18189.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18189 : StrictCut c18189 := physical c18189 f18189 t18189 check18189
theorem check18430 : FifthStrict.CornerKernel.rawCheck f18430 t18430 c18430.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18430 : StrictCut c18430 := physical c18430 f18430 t18430 check18430
theorem check18436 : FifthStrict.CornerKernel.rawCheck f18436 t18436 c18436.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18436 : StrictCut c18436 := physical c18436 f18436 t18436 check18436
theorem check18529 : FifthStrict.CornerKernel.rawCheck f18529 t18529 c18529.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18529 : StrictCut c18529 := physical c18529 f18529 t18529 check18529
theorem check18630 : FifthStrict.CornerKernel.rawCheck f18630 t18630 c18630.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18630 : StrictCut c18630 := physical c18630 f18630 t18630 check18630
theorem check18884 : FifthStrict.CornerKernel.rawCheck f18884 t18884 c18884.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18884 : StrictCut c18884 := physical c18884 f18884 t18884 check18884
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17892
  · exact area18021
  · exact area18189
  · exact area18430
  · exact area18436
  · exact area18529
  · exact area18630
  · exact area18884
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0240

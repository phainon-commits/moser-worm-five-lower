import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0073
def c403 : Cut := ⟨403,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f403 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t403 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
def c410 : Cut := ⟨410,[(70742377520284405,75458536021636699),(84890853024341283,86659412462348393),(0,3537118876014220),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-13319446338264068),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f410 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t410 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c423 : Cut := ⟨423,[(16506554754733027,17685594380071100),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-2335545870052069,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f423 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t423 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def c435 : Cut := ⟨435,[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-27196967933712784,-21757574346970227),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-4305441243766195,-2088634038897644),(-6799241983428197,-5439393586742557),(4305441243766194,6430497514146250)]⟩
def f435 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 5, 2, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t435 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c437 : Cut := ⟨437,[(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-2201936679186942),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f437 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 5, 2, 6, 12, 1, 9, 8, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)))⟩]
def t437 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c443 : Cut := ⟨443,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f443 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t443 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c444 : Cut := ⟨444,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8479312526578536,-4305441243766195),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f444 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t444 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c445 : Cut := ⟨445,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f445 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t445 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c403,c410,c423,c435,c437,c443,c444,c445]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f403,t403,c403.box),(f410,t410,c410.box),(f423,t423,c423.box),(f435,t435,c435.box),(f437,t437,c437.box),(f443,t443,c443.box),(f444,t444,c444.box),(f445,t445,c445.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check403 : FifthStrict.CornerKernel.rawCheck f403 t403 c403.box = true := check_of_batch batchCheckOK 0 rfl
theorem area403 : StrictCut c403 := physical c403 f403 t403 check403
theorem check410 : FifthStrict.CornerKernel.rawCheck f410 t410 c410.box = true := check_of_batch batchCheckOK 1 rfl
theorem area410 : StrictCut c410 := physical c410 f410 t410 check410
theorem check423 : FifthStrict.CornerKernel.rawCheck f423 t423 c423.box = true := check_of_batch batchCheckOK 2 rfl
theorem area423 : StrictCut c423 := physical c423 f423 t423 check423
theorem check435 : FifthStrict.CornerKernel.rawCheck f435 t435 c435.box = true := check_of_batch batchCheckOK 3 rfl
theorem area435 : StrictCut c435 := physical c435 f435 t435 check435
theorem check437 : FifthStrict.CornerKernel.rawCheck f437 t437 c437.box = true := check_of_batch batchCheckOK 4 rfl
theorem area437 : StrictCut c437 := physical c437 f437 t437 check437
theorem check443 : FifthStrict.CornerKernel.rawCheck f443 t443 c443.box = true := check_of_batch batchCheckOK 5 rfl
theorem area443 : StrictCut c443 := physical c443 f443 t443 check443
theorem check444 : FifthStrict.CornerKernel.rawCheck f444 t444 c444.box = true := check_of_batch batchCheckOK 6 rfl
theorem area444 : StrictCut c444 := physical c444 f444 t444 check444
theorem check445 : FifthStrict.CornerKernel.rawCheck f445 t445 c445.box = true := check_of_batch batchCheckOK 7 rfl
theorem area445 : StrictCut c445 := physical c445 f445 t445 check445
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area403
  · exact area410
  · exact area423
  · exact area435
  · exact area437
  · exact area443
  · exact area444
  · exact area445
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0073

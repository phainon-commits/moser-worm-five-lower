import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0470
def c33765 : Cut := ⟨33765,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-11665786524624495,-10763603109415486),(4079545190056917,5439393586742556),(-12626003684919771,-10763603109415486),(1359848396685639,5123500300239685),(-4305441243766195,-2152720621883098)]⟩
def f33765 : AnnotatedLeaf := [⟨⟨66829851331042907,[0, 9, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5227742706885028,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33765 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def c33767 : Cut := ⟨33767,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]⟩
def f33767 : AnnotatedLeaf := [⟨⟨28290473196234152,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨43767120841693783,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33767 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c34014 : Cut := ⟨34014,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-5213513926135923),(0,1359848396685639),(0,1076360310941548)]⟩
def f34014 : AnnotatedLeaf := [⟨⟨19854306018776954,[12, 0, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨52203288019150981,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34014 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c34060 : Cut := ⟨34060,[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(21222713256085320,28296951008113761),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,3411553098782831),(-16318180760227671,-10878787173485114),(-12436291171912655,-8610882487532389)]⟩
def f34060 : AnnotatedLeaf := [⟨⟨19102538507666476,[9, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨52955055530261459,[9, 5, 3, 1, 6, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t34060 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c34064 : Cut := ⟨34064,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12626228504613170,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34064 : AnnotatedLeaf := [⟨⟨32096314352723042,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39961279685204893,[0, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t34064 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c34066 : Cut := ⟨34066,[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]⟩
def f34066 : AnnotatedLeaf := [⟨⟨42974030894475940,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29083563143451995,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t34066 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))
def c34108 : Cut := ⟨34108,[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f34108 : AnnotatedLeaf := [⟨⟨10690960695944345,[5, 6, 2, 7, 1, 9, 10]⟩,.terminal⟩,⟨⟨61366633341983590,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34108 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c34256 : Cut := ⟨34256,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(219301370312881648,222838489188895868),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5823425975319575,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f34256 : AnnotatedLeaf := [⟨⟨30906533875556320,[4, 0, 5, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41151060162371615,[11, 5, 1, 9, 10]⟩,.terminal⟩]
def t34256 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c33765,c33767,c34014,c34060,c34064,c34066,c34108,c34256]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33765,t33765,c33765.box),(f33767,t33767,c33767.box),(f34014,t34014,c34014.box),(f34060,t34060,c34060.box),(f34064,t34064,c34064.box),(f34066,t34066,c34066.box),(f34108,t34108,c34108.box),(f34256,t34256,c34256.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33765 : FifthStrict.CornerKernel.rawCheck f33765 t33765 c33765.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33765 : StrictCut c33765 := physical c33765 f33765 t33765 check33765
theorem check33767 : FifthStrict.CornerKernel.rawCheck f33767 t33767 c33767.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33767 : StrictCut c33767 := physical c33767 f33767 t33767 check33767
theorem check34014 : FifthStrict.CornerKernel.rawCheck f34014 t34014 c34014.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34014 : StrictCut c34014 := physical c34014 f34014 t34014 check34014
theorem check34060 : FifthStrict.CornerKernel.rawCheck f34060 t34060 c34060.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34060 : StrictCut c34060 := physical c34060 f34060 t34060 check34060
theorem check34064 : FifthStrict.CornerKernel.rawCheck f34064 t34064 c34064.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34064 : StrictCut c34064 := physical c34064 f34064 t34064 check34064
theorem check34066 : FifthStrict.CornerKernel.rawCheck f34066 t34066 c34066.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34066 : StrictCut c34066 := physical c34066 f34066 t34066 check34066
theorem check34108 : FifthStrict.CornerKernel.rawCheck f34108 t34108 c34108.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34108 : StrictCut c34108 := physical c34108 f34108 t34108 check34108
theorem check34256 : FifthStrict.CornerKernel.rawCheck f34256 t34256 c34256.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34256 : StrictCut c34256 := physical c34256 f34256 t34256 check34256
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33765
  · exact area33767
  · exact area34014
  · exact area34060
  · exact area34064
  · exact area34066
  · exact area34108
  · exact area34256
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0470

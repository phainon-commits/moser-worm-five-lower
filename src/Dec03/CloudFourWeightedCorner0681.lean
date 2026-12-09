import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0681
def c26127 : Cut := ⟨26127,[(56593902016227524,61310060517579817),(14148475504056880,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f26127 : AnnotatedLeaf := [⟨⟨7980863062943693,[0, 9, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨50378784456227472,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13697946518756770,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t26127 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c26202 : Cut := ⟨26202,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-9687242798473938,-9149062643003164),(0,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f26202 : AnnotatedLeaf := [⟨⟨34642275314894888,[0, 8, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21998734901256512,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15416583821776535,[5, 10, 1, 3, 7, 0, 9, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t26202 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done .done)) .done) .done)
def c26350 : Cut := ⟨26350,[(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f26350 : AnnotatedLeaf := [⟨⟨17877325438013860,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35433478506070442,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18746790093843632,[4, 7, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t26350 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)
def c26380 : Cut := ⟨26380,[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,10611356628042660),(-2719696793371279,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26380 : AnnotatedLeaf := [⟨⟨24891150097490558,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27443910056500612,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨19722533883936764,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t26380 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done)
def c26515 : Cut := ⟨26515,[(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f26515 : AnnotatedLeaf := [⟨⟨33036997347792982,[0, 9, 7, 2, 8, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21537253137110085,[0, 9, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17483343553024868,[0, 2, 8, 3, 6, 12]⟩,(.cut 1 3 true (.side 8 true) .terminal .terminal)⟩]
def t26515 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)
def c26538 : Cut := ⟨26538,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,12370149506345241),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f26538 : AnnotatedLeaf := [⟨⟨1215831313808234,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34342501782238956,[0, 8, 3, 11, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨36499260941880744,[0, 2, 5, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26538 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done)
def c26606 : Cut := ⟨26606,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26606 : AnnotatedLeaf := [⟨⟨21471482568151966,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42573201376325523,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8012910093450446,[2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26606 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)
def c26607 : Cut := ⟨26607,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-21757574346970227,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26607 : AnnotatedLeaf := [⟨⟨13979961193148824,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨8562610600883222,[4, 0, 9, 2, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨49515022243895889,[2, 10, 1, 11, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t26607 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)
def cuts : List Cut := [c26127,c26202,c26350,c26380,c26515,c26538,c26606,c26607]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26127,t26127,c26127.box),(f26202,t26202,c26202.box),(f26350,t26350,c26350.box),(f26380,t26380,c26380.box),(f26515,t26515,c26515.box),(f26538,t26538,c26538.box),(f26606,t26606,c26606.box),(f26607,t26607,c26607.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26127 : FifthStrict.CornerKernel.rawCheck f26127 t26127 c26127.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26127 : StrictCut c26127 := physical c26127 f26127 t26127 check26127
theorem check26202 : FifthStrict.CornerKernel.rawCheck f26202 t26202 c26202.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26202 : StrictCut c26202 := physical c26202 f26202 t26202 check26202
theorem check26350 : FifthStrict.CornerKernel.rawCheck f26350 t26350 c26350.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26350 : StrictCut c26350 := physical c26350 f26350 t26350 check26350
theorem check26380 : FifthStrict.CornerKernel.rawCheck f26380 t26380 c26380.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26380 : StrictCut c26380 := physical c26380 f26380 t26380 check26380
theorem check26515 : FifthStrict.CornerKernel.rawCheck f26515 t26515 c26515.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26515 : StrictCut c26515 := physical c26515 f26515 t26515 check26515
theorem check26538 : FifthStrict.CornerKernel.rawCheck f26538 t26538 c26538.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26538 : StrictCut c26538 := physical c26538 f26538 t26538 check26538
theorem check26606 : FifthStrict.CornerKernel.rawCheck f26606 t26606 c26606.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26606 : StrictCut c26606 := physical c26606 f26606 t26606 check26606
theorem check26607 : FifthStrict.CornerKernel.rawCheck f26607 t26607 c26607.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26607 : StrictCut c26607 := physical c26607 f26607 t26607 check26607
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26127
  · exact area26202
  · exact area26350
  · exact area26380
  · exact area26515
  · exact area26538
  · exact area26606
  · exact area26607
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0681

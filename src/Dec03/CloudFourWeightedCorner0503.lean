import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0503
def c30492 : Cut := ⟨30492,[(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,13703612033390057),(-20356928201548209,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]⟩
def f30492 : AnnotatedLeaf := [⟨⟨8710673031902881,[0, 1, 11, 6, 4, 7, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26884642651036292,[0, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨36462278354988761,[9, 0, 2, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30492 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)
def c30497 : Cut := ⟨30497,[(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30497 : AnnotatedLeaf := [⟨⟨26935435229504658,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3606525236087438,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41515633572335838,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30497 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done .done)))
def c30753 : Cut := ⟨30753,[(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,12436781884128053),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f30753 : AnnotatedLeaf := [⟨⟨30395472163256156,[0, 8, 5, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33462023085445395,[12, 0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8200098789226383,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30753 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)
def c30754 : Cut := ⟨30754,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30754 : AnnotatedLeaf := [⟨⟨38921509427882270,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3045476021488184,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30090608588557481,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30754 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c30880 : Cut := ⟨30880,[(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4374000441613580,8610882487532388),(0,2719696793371278),(-1076360310941549,0)]⟩
def f30880 : AnnotatedLeaf := [⟨⟨26838261915942652,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17129349957789629,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28089982164195654,[0, 9, 2, 3, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t30880 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c30890 : Cut := ⟨30890,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f30890 : AnnotatedLeaf := [⟨⟨24192544132354323,[0, 9, 8, 2, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8212927707096114,[0, 9, 8, 2, 5, 3, 1, 4]⟩,(.cut 4 7 true (.side 3 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39652122198477498,[0, 9, 8, 2, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30890 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done))
def c31245 : Cut := ⟨31245,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31245 : AnnotatedLeaf := [⟨⟨17541297080467673,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5247180021456797,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49269116936003464,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31245 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c31431 : Cut := ⟨31431,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f31431 : AnnotatedLeaf := [⟨⟨18374411868180745,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27036895519379634,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26646286650367556,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31431 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c30492,c30497,c30753,c30754,c30880,c30890,c31245,c31431]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30492,t30492,c30492.box),(f30497,t30497,c30497.box),(f30753,t30753,c30753.box),(f30754,t30754,c30754.box),(f30880,t30880,c30880.box),(f30890,t30890,c30890.box),(f31245,t31245,c31245.box),(f31431,t31431,c31431.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30492 : FifthStrict.CornerKernel.rawCheck f30492 t30492 c30492.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30492 : StrictCut c30492 := physical c30492 f30492 t30492 check30492
theorem check30497 : FifthStrict.CornerKernel.rawCheck f30497 t30497 c30497.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30497 : StrictCut c30497 := physical c30497 f30497 t30497 check30497
theorem check30753 : FifthStrict.CornerKernel.rawCheck f30753 t30753 c30753.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30753 : StrictCut c30753 := physical c30753 f30753 t30753 check30753
theorem check30754 : FifthStrict.CornerKernel.rawCheck f30754 t30754 c30754.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30754 : StrictCut c30754 := physical c30754 f30754 t30754 check30754
theorem check30880 : FifthStrict.CornerKernel.rawCheck f30880 t30880 c30880.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30880 : StrictCut c30880 := physical c30880 f30880 t30880 check30880
theorem check30890 : FifthStrict.CornerKernel.rawCheck f30890 t30890 c30890.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30890 : StrictCut c30890 := physical c30890 f30890 t30890 check30890
theorem check31245 : FifthStrict.CornerKernel.rawCheck f31245 t31245 c31245.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31245 : StrictCut c31245 := physical c31245 f31245 t31245 check31245
theorem check31431 : FifthStrict.CornerKernel.rawCheck f31431 t31431 c31431.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31431 : StrictCut c31431 := physical c31431 f31431 t31431 check31431
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30492
  · exact area30497
  · exact area30753
  · exact area30754
  · exact area30880
  · exact area30890
  · exact area31245
  · exact area31431
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0503

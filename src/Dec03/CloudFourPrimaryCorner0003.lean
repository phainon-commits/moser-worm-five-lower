import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0003
def c778 : Cut := ⟨778,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11087741946404118),(16318180760227669,21757574346970226),(8610882487532388,16488072390842774),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]⟩
def f778 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t778 : CornerProof.Search := (.branch (1,1) .done .done)
def c779 : Cut := ⟨779,[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11075154925877573),(16318180760227669,21757574346970226),(8610882487532388,16500049083547818),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]⟩
def f779 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t779 : CornerProof.Search := (.branch (1,1) .done .done)
def c792 : Cut := ⟨792,[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5003489818521396,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f792 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t792 : CornerProof.Search := (.branch (2,3) .done .done)
def c828 : Cut := ⟨828,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,16266708579654498),(-5439393586742557,0),(8610882487532388,13694242384437305),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f828 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t828 : CornerProof.Search := (.branch (2,0) .done .done)
def c829 : Cut := ⟨829,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4794978199805724,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def f829 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t829 : CornerProof.Search := (.branch (2,3) .done .done)
def c831 : Cut := ⟨831,[(0,1179039625338073),(120262041784483484,123799160660497704),(225491328345906533,226375608064910089),(-2719696793371279,-1359848396685640),(4305441243766194,6157973531766986),(-2719696793371279,0),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1614540466412322,2152720621883097)]⟩
def f831 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t831 : CornerProof.Search := (.branch (1,1) .done .done)
def c845 : Cut := ⟨845,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-5150682586438612,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2561029213891492),(-2719696793371279,0),(-2043600204351761,0)]⟩
def f845 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t845 : CornerProof.Search := (.branch (2,1) .done .done)
def c850 : Cut := ⟨850,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2014764916945603),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f850 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t850 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c778,c779,c792,c828,c829,c831,c845,c850]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f778,t778,c778.box),(f779,t779,c779.box),(f792,t792,c792.box),(f828,t828,c828.box),(f829,t829,c829.box),(f831,t831,c831.box),(f845,t845,c845.box),(f850,t850,c850.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check778 : FifthStrict.CornerKernel.rawCheck f778 t778 c778.box = true := check_of_batch batchCheckOK 0 rfl
theorem area778 : StrictCut c778 := physical c778 f778 t778 check778
theorem check779 : FifthStrict.CornerKernel.rawCheck f779 t779 c779.box = true := check_of_batch batchCheckOK 1 rfl
theorem area779 : StrictCut c779 := physical c779 f779 t779 check779
theorem check792 : FifthStrict.CornerKernel.rawCheck f792 t792 c792.box = true := check_of_batch batchCheckOK 2 rfl
theorem area792 : StrictCut c792 := physical c792 f792 t792 check792
theorem check828 : FifthStrict.CornerKernel.rawCheck f828 t828 c828.box = true := check_of_batch batchCheckOK 3 rfl
theorem area828 : StrictCut c828 := physical c828 f828 t828 check828
theorem check829 : FifthStrict.CornerKernel.rawCheck f829 t829 c829.box = true := check_of_batch batchCheckOK 4 rfl
theorem area829 : StrictCut c829 := physical c829 f829 t829 check829
theorem check831 : FifthStrict.CornerKernel.rawCheck f831 t831 c831.box = true := check_of_batch batchCheckOK 5 rfl
theorem area831 : StrictCut c831 := physical c831 f831 t831 check831
theorem check845 : FifthStrict.CornerKernel.rawCheck f845 t845 c845.box = true := check_of_batch batchCheckOK 6 rfl
theorem area845 : StrictCut c845 := physical c845 f845 t845 check845
theorem check850 : FifthStrict.CornerKernel.rawCheck f850 t850 c850.box = true := check_of_batch batchCheckOK 7 rfl
theorem area850 : StrictCut c850 := physical c850 f850 t850 check850
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area778
  · exact area779
  · exact area792
  · exact area828
  · exact area829
  · exact area831
  · exact area845
  · exact area850
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0003

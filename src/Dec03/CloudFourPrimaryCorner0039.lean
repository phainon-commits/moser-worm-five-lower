import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0039
def c807 : Cut := ⟨807,[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(0,2719696793371278),(4544420974968922,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f807 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t807 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c836 : Cut := ⟨836,[(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20265343720101943,-16318180760227671),(3260072183444418,4305441243766194),(0,2719696793371278),(8610882487532388,11246757924351077)]⟩
def f836 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 12, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t836 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c846 : Cut := ⟨846,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8295720585609002,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f846 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t846 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c848 : Cut := ⟨848,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,-1747559505582278),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f848 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t848 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c860 : Cut := ⟨860,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2036001731060462,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f860 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t860 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c864 : Cut := ⟨864,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3214281744161136,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f864 : AnnotatedLeaf := [⟨⟨72057594037927936,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩]
def t864 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c951 : Cut := ⟨951,[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8168804104078118,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-5816222377643602),(-5779355685913967,-5439393586742557),(-2152720621883098,0)]⟩
def f951 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t951 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c983 : Cut := ⟨983,[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2446398552144076),(-2719696793371279,-1359848396685640),(538180155470774,807270233206161)]⟩
def f983 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t983 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c807,c836,c846,c848,c860,c864,c951,c983]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f807,t807,c807.box),(f836,t836,c836.box),(f846,t846,c846.box),(f848,t848,c848.box),(f860,t860,c860.box),(f864,t864,c864.box),(f951,t951,c951.box),(f983,t983,c983.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check807 : FifthStrict.CornerKernel.rawCheck f807 t807 c807.box = true := check_of_batch batchCheckOK 0 rfl
theorem area807 : StrictCut c807 := physical c807 f807 t807 check807
theorem check836 : FifthStrict.CornerKernel.rawCheck f836 t836 c836.box = true := check_of_batch batchCheckOK 1 rfl
theorem area836 : StrictCut c836 := physical c836 f836 t836 check836
theorem check846 : FifthStrict.CornerKernel.rawCheck f846 t846 c846.box = true := check_of_batch batchCheckOK 2 rfl
theorem area846 : StrictCut c846 := physical c846 f846 t846 check846
theorem check848 : FifthStrict.CornerKernel.rawCheck f848 t848 c848.box = true := check_of_batch batchCheckOK 3 rfl
theorem area848 : StrictCut c848 := physical c848 f848 t848 check848
theorem check860 : FifthStrict.CornerKernel.rawCheck f860 t860 c860.box = true := check_of_batch batchCheckOK 4 rfl
theorem area860 : StrictCut c860 := physical c860 f860 t860 check860
theorem check864 : FifthStrict.CornerKernel.rawCheck f864 t864 c864.box = true := check_of_batch batchCheckOK 5 rfl
theorem area864 : StrictCut c864 := physical c864 f864 t864 check864
theorem check951 : FifthStrict.CornerKernel.rawCheck f951 t951 c951.box = true := check_of_batch batchCheckOK 6 rfl
theorem area951 : StrictCut c951 := physical c951 f951 t951 check951
theorem check983 : FifthStrict.CornerKernel.rawCheck f983 t983 c983.box = true := check_of_batch batchCheckOK 7 rfl
theorem area983 : StrictCut c983 := physical c983 f983 t983 check983
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area807
  · exact area836
  · exact area846
  · exact area848
  · exact area860
  · exact area864
  · exact area951
  · exact area983
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0039

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0658
def c26971 : Cut := ⟨26971,[(66026219018932111,70742377520284405),(311266461089251372,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f26971 : AnnotatedLeaf := [⟨⟨71119535812778421,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨938058225149514,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26971 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c27008 : Cut := ⟨27008,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27008 : AnnotatedLeaf := [⟨⟨58625479022086915,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13432115015841020,[4, 9, 2, 1, 11]⟩,.terminal⟩]
def t27008 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)
def c27020 : Cut := ⟨27020,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27020 : AnnotatedLeaf := [⟨⟨47546827501458652,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24510766536469283,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t27020 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done) .done)
def c27443 : Cut := ⟨27443,[(4716158501352293,9432317002704587),(438602740625763297,452751216129820178),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27443 : AnnotatedLeaf := [⟨⟨28510536944310795,[8, 11, 2, 12, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43547057093617140,[2, 6, 12, 1, 9, 4, 11, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t27443 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done)
def c27513 : Cut := ⟨27513,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27513 : AnnotatedLeaf := [⟨⟨49383887150522055,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨22673706887405880,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t27513 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def c27570 : Cut := ⟨27570,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27570 : AnnotatedLeaf := [⟨⟨2732996247330076,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨69324597790597859,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def t27570 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done)
def c27982 : Cut := ⟨27982,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-2152720621883098,-1614540466412324),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f27982 : AnnotatedLeaf := [⟨⟨38731093056296591,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33326500981631344,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t27982 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)
def c28055 : Cut := ⟨28055,[(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f28055 : AnnotatedLeaf := [⟨⟨61598292165747253,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10459301872180682,[2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t28055 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
def cuts : List Cut := [c26971,c27008,c27020,c27443,c27513,c27570,c27982,c28055]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26971,t26971,c26971.box),(f27008,t27008,c27008.box),(f27020,t27020,c27020.box),(f27443,t27443,c27443.box),(f27513,t27513,c27513.box),(f27570,t27570,c27570.box),(f27982,t27982,c27982.box),(f28055,t28055,c28055.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26971 : FifthStrict.CornerKernel.rawCheck f26971 t26971 c26971.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26971 : StrictCut c26971 := physical c26971 f26971 t26971 check26971
theorem check27008 : FifthStrict.CornerKernel.rawCheck f27008 t27008 c27008.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27008 : StrictCut c27008 := physical c27008 f27008 t27008 check27008
theorem check27020 : FifthStrict.CornerKernel.rawCheck f27020 t27020 c27020.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27020 : StrictCut c27020 := physical c27020 f27020 t27020 check27020
theorem check27443 : FifthStrict.CornerKernel.rawCheck f27443 t27443 c27443.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27443 : StrictCut c27443 := physical c27443 f27443 t27443 check27443
theorem check27513 : FifthStrict.CornerKernel.rawCheck f27513 t27513 c27513.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27513 : StrictCut c27513 := physical c27513 f27513 t27513 check27513
theorem check27570 : FifthStrict.CornerKernel.rawCheck f27570 t27570 c27570.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27570 : StrictCut c27570 := physical c27570 f27570 t27570 check27570
theorem check27982 : FifthStrict.CornerKernel.rawCheck f27982 t27982 c27982.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27982 : StrictCut c27982 := physical c27982 f27982 t27982 check27982
theorem check28055 : FifthStrict.CornerKernel.rawCheck f28055 t28055 c28055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28055 : StrictCut c28055 := physical c28055 f28055 t28055 check28055
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26971
  · exact area27008
  · exact area27020
  · exact area27443
  · exact area27513
  · exact area27570
  · exact area27982
  · exact area28055
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0658

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0640
def c26419 : Cut := ⟨26419,[(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,0),(856559428967955,6458161865649291)]⟩
def f26419 : AnnotatedLeaf := [⟨⟨6246396624143628,[7, 9, 1, 6, 4]⟩,.terminal⟩,⟨⟨20728290826752434,[7, 0, 8, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11297877443761150,[7, 0, 8, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12919435669692862,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3326402996869778,[0, 8, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨13397455011480945,[7, 0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨4141735465227135,[0, 8, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t26419 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c26559 : Cut := ⟨26559,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26559 : AnnotatedLeaf := [⟨⟨16347979169435738,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6091358159576365,[9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22149885648699043,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3619054037684526,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8527814276952682,[2, 7, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13674598187265872,[2, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1646904558313705,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26559 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def c26616 : Cut := ⟨26616,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f26616 : AnnotatedLeaf := [⟨⟨19450521851040605,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4197324588519806,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14043481115214762,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6674071421372054,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5931849956204533,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15568391734476692,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6191953371099480,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26616 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c26658 : Cut := ⟨26658,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26658 : AnnotatedLeaf := [⟨⟨1108436965100314,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14075718385750638,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19069165897678938,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5567311380600190,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14257514219131183,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5553855273431954,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12425591916234714,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26658 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
def c26932 : Cut := ⟨26932,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26932 : AnnotatedLeaf := [⟨⟨3311832525647980,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5188958720889389,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4355857352597004,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23299133464288188,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6984783917963571,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19251403463362340,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9665624593179460,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26932 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))
def c27637 : Cut := ⟨27637,[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27637 : AnnotatedLeaf := [⟨⟨3531589737407754,[0, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨8954441710805370,[4, 7, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨433628189401442,[2, 5, 10, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7501657932929239,[2, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7818789961531217,[0, 7, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37816299418015756,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6001187087837153,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t27637 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c27680 : Cut := ⟨27680,[(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,0),(-2152720621883098,0)]⟩
def f27680 : AnnotatedLeaf := [⟨⟨2627322990412597,[0, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨8495798430907486,[0, 2, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨22133253364767549,[2, 5, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22760198819748504,[0, 8, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨3223997050168490,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1294030088277440,[9, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522993293645865,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩]
def t27680 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def c27952 : Cut := ⟨27952,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21282390543087111,-10878787173485114),(-12158499779409218,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f27952 : AnnotatedLeaf := [⟨⟨16324256063771939,[8, 5, 1, 9, 10, 11, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨740829239652284,[8, 5, 1, 10, 11]⟩,.terminal⟩,⟨⟨10141913524574797,[8, 5, 12, 1, 10, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21014259242683733,[8, 1, 6, 10, 11, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4528374753054617,[8, 12, 1, 9, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨18041271866733999,[2, 1, 9, 4, 11, 0, 7]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1266689347456563,[2, 1, 10, 11, 0]⟩,.terminal⟩]
def t27952 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c26419,c26559,c26616,c26658,c26932,c27637,c27680,c27952]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26419,t26419,c26419.box),(f26559,t26559,c26559.box),(f26616,t26616,c26616.box),(f26658,t26658,c26658.box),(f26932,t26932,c26932.box),(f27637,t27637,c27637.box),(f27680,t27680,c27680.box),(f27952,t27952,c27952.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26419 : FifthStrict.CornerKernel.rawCheck f26419 t26419 c26419.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26419 : StrictCut c26419 := physical c26419 f26419 t26419 check26419
theorem check26559 : FifthStrict.CornerKernel.rawCheck f26559 t26559 c26559.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26559 : StrictCut c26559 := physical c26559 f26559 t26559 check26559
theorem check26616 : FifthStrict.CornerKernel.rawCheck f26616 t26616 c26616.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26616 : StrictCut c26616 := physical c26616 f26616 t26616 check26616
theorem check26658 : FifthStrict.CornerKernel.rawCheck f26658 t26658 c26658.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26658 : StrictCut c26658 := physical c26658 f26658 t26658 check26658
theorem check26932 : FifthStrict.CornerKernel.rawCheck f26932 t26932 c26932.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26932 : StrictCut c26932 := physical c26932 f26932 t26932 check26932
theorem check27637 : FifthStrict.CornerKernel.rawCheck f27637 t27637 c27637.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27637 : StrictCut c27637 := physical c27637 f27637 t27637 check27637
theorem check27680 : FifthStrict.CornerKernel.rawCheck f27680 t27680 c27680.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27680 : StrictCut c27680 := physical c27680 f27680 t27680 check27680
theorem check27952 : FifthStrict.CornerKernel.rawCheck f27952 t27952 c27952.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27952 : StrictCut c27952 := physical c27952 f27952 t27952 check27952
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26419
  · exact area26559
  · exact area26616
  · exact area26658
  · exact area26932
  · exact area27637
  · exact area27680
  · exact area27952
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0640

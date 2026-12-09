import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0703
def c15302 : Cut := ⟨15302,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15302 : AnnotatedLeaf := [⟨⟨40581847034934120,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5673187621132751,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15723585921751067,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨10078973460109996,[2, 10, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t15302 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c15442 : Cut := ⟨15442,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15442 : AnnotatedLeaf := [⟨⟨33187524941162273,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25263198418596790,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6299371355914076,[6, 2, 7, 10, 1, 3, 12, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨7307499322254795,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩]
def t15442 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c15587 : Cut := ⟨15587,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f15587 : AnnotatedLeaf := [⟨⟨9742232830788041,[0, 9, 8, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1021231711874109,[0, 9, 8, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨48235383497005674,[8, 10, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13058745998260111,[0, 7, 8, 2, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t15587 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def c15827 : Cut := ⟨15827,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-3624373041046030,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15827 : AnnotatedLeaf := [⟨⟨19165841464316766,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9207551143565402,[4, 9, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26835460604916833,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16848740825128933,[4, 0, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t15827 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) .done .done))))
def c15902 : Cut := ⟨15902,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f15902 : AnnotatedLeaf := [⟨⟨51147984831594370,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6099753439642783,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7983622132254920,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6826233634435862,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15902 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c15941 : Cut := ⟨15941,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15941 : AnnotatedLeaf := [⟨⟨12681591710525204,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13708483617441694,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34877491371025930,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10790027338935106,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15941 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c15976 : Cut := ⟨15976,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15976 : AnnotatedLeaf := [⟨⟨23327588647914251,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45216234339176233,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2900499748064074,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨613271302773376,[0, 9, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15976 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done)
def c16194 : Cut := ⟨16194,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16432982198472957),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f16194 : AnnotatedLeaf := [⟨⟨931986075815126,[4, 12, 0, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14071359766002472,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18661012229497724,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38393235966612612,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t16194 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c15302,c15442,c15587,c15827,c15902,c15941,c15976,c16194]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15302,t15302,c15302.box),(f15442,t15442,c15442.box),(f15587,t15587,c15587.box),(f15827,t15827,c15827.box),(f15902,t15902,c15902.box),(f15941,t15941,c15941.box),(f15976,t15976,c15976.box),(f16194,t16194,c16194.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15302 : FifthStrict.CornerKernel.rawCheck f15302 t15302 c15302.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15302 : StrictCut c15302 := physical c15302 f15302 t15302 check15302
theorem check15442 : FifthStrict.CornerKernel.rawCheck f15442 t15442 c15442.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15442 : StrictCut c15442 := physical c15442 f15442 t15442 check15442
theorem check15587 : FifthStrict.CornerKernel.rawCheck f15587 t15587 c15587.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15587 : StrictCut c15587 := physical c15587 f15587 t15587 check15587
theorem check15827 : FifthStrict.CornerKernel.rawCheck f15827 t15827 c15827.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15827 : StrictCut c15827 := physical c15827 f15827 t15827 check15827
theorem check15902 : FifthStrict.CornerKernel.rawCheck f15902 t15902 c15902.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15902 : StrictCut c15902 := physical c15902 f15902 t15902 check15902
theorem check15941 : FifthStrict.CornerKernel.rawCheck f15941 t15941 c15941.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15941 : StrictCut c15941 := physical c15941 f15941 t15941 check15941
theorem check15976 : FifthStrict.CornerKernel.rawCheck f15976 t15976 c15976.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15976 : StrictCut c15976 := physical c15976 f15976 t15976 check15976
theorem check16194 : FifthStrict.CornerKernel.rawCheck f16194 t16194 c16194.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16194 : StrictCut c16194 := physical c16194 f16194 t16194 check16194
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15302
  · exact area15442
  · exact area15587
  · exact area15827
  · exact area15902
  · exact area15941
  · exact area15976
  · exact area16194
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0703

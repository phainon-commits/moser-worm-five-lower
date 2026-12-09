import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0139
def c33819 : Cut := ⟨33819,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]⟩
def f33819 : AnnotatedLeaf := [⟨⟨31100996281047229,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13611495334554226,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12581917119505109,[2, 7, 1, 11, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨14763185302821370,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33819 : CornerProof.Search := (.branch (2,1) .done .done)
def c33889 : Cut := ⟨33889,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33889 : AnnotatedLeaf := [⟨⟨26415584607337529,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27040248287172624,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5723672756782792,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12878088386634989,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33889 : CornerProof.Search := (.branch (1,0) .done .done)
def c33957 : Cut := ⟨33957,[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12831156699177335),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f33957 : AnnotatedLeaf := [⟨⟨16088547907777977,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5691339649646845,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30694997783446095,[0, 9, 6, 10, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19582708697057017,[0, 6, 10, 3, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33957 : CornerProof.Search := (.branch (2,0) .done .done)
def c34140 : Cut := ⟨34140,[(66026219018932111,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-11765134491252408,-8610882487532389),(14958332363542030,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f34140 : AnnotatedLeaf := [⟨⟨14653772346112013,[0, 9, 2, 5, 11, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨9296939823245490,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27972161108386775,[0, 5, 10, 3, 7, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20134720760183656,[0, 9, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t34140 : CornerProof.Search := (.branch (0,3) .done .done)
def c34147 : Cut := ⟨34147,[(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9418152720738551,-9149062643003164),(10878787173485113,11558711371827932),(-12378143575827809,-12109053498092422),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f34147 : AnnotatedLeaf := [⟨⟨5640123345590101,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨24087432422894504,[0, 9, 8, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2477633717719666,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨39852404551723662,[0, 9, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t34147 : CornerProof.Search := (.branch (2,3) .done .done)
def c34209 : Cut := ⟨34209,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f34209 : AnnotatedLeaf := [⟨⟨727966671626967,[9, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24914629895501479,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29469731030885921,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16945266439913568,[9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t34209 : CornerProof.Search := (.branch (1,0) .done .done)
def c34315 : Cut := ⟨34315,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f34315 : AnnotatedLeaf := [⟨⟨33445969196508528,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6138638887880901,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨21313535183011054,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11159450770527451,[2, 5, 10, 1, 6, 4, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t34315 : CornerProof.Search := (.branch (0,1) .done .done)
def c34345 : Cut := ⟨34345,[(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8341792409797000,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f34345 : AnnotatedLeaf := [⟨⟨21224672431487402,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12546640544256948,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12190394284160649,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26095886778022935,[0, 9, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t34345 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c33819,c33889,c33957,c34140,c34147,c34209,c34315,c34345]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33819,t33819,c33819.box),(f33889,t33889,c33889.box),(f33957,t33957,c33957.box),(f34140,t34140,c34140.box),(f34147,t34147,c34147.box),(f34209,t34209,c34209.box),(f34315,t34315,c34315.box),(f34345,t34345,c34345.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33819 : FifthStrict.CornerKernel.rawCheck f33819 t33819 c33819.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33819 : StrictCut c33819 := physical c33819 f33819 t33819 check33819
theorem check33889 : FifthStrict.CornerKernel.rawCheck f33889 t33889 c33889.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33889 : StrictCut c33889 := physical c33889 f33889 t33889 check33889
theorem check33957 : FifthStrict.CornerKernel.rawCheck f33957 t33957 c33957.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33957 : StrictCut c33957 := physical c33957 f33957 t33957 check33957
theorem check34140 : FifthStrict.CornerKernel.rawCheck f34140 t34140 c34140.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34140 : StrictCut c34140 := physical c34140 f34140 t34140 check34140
theorem check34147 : FifthStrict.CornerKernel.rawCheck f34147 t34147 c34147.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34147 : StrictCut c34147 := physical c34147 f34147 t34147 check34147
theorem check34209 : FifthStrict.CornerKernel.rawCheck f34209 t34209 c34209.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34209 : StrictCut c34209 := physical c34209 f34209 t34209 check34209
theorem check34315 : FifthStrict.CornerKernel.rawCheck f34315 t34315 c34315.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34315 : StrictCut c34315 := physical c34315 f34315 t34315 check34315
theorem check34345 : FifthStrict.CornerKernel.rawCheck f34345 t34345 c34345.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34345 : StrictCut c34345 := physical c34345 f34345 t34345 check34345
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33819
  · exact area33889
  · exact area33957
  · exact area34140
  · exact area34147
  · exact area34209
  · exact area34315
  · exact area34345
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0139

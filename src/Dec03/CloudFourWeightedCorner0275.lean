import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0275
def c16616 : Cut := ⟨16616,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16616 : AnnotatedLeaf := [⟨⟨10931112371856506,[0, 2, 1, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10924059374552074,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨50202422291519354,[0, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16616 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done .done) .done)
def c16861 : Cut := ⟨16861,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f16861 : AnnotatedLeaf := [⟨⟨40414434906129862,[2, 7, 1, 11, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5880556118176605,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25762603013621468,[4, 0, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩]
def t16861 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c16890 : Cut := ⟨16890,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16890 : AnnotatedLeaf := [⟨⟨23819847700356164,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24801808599940354,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23435937737631416,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16890 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c16970 : Cut := ⟨16970,[(56593902016227524,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]⟩
def f16970 : AnnotatedLeaf := [⟨⟨23745320812940423,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20024176948838391,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28288096276149120,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t16970 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c17038 : Cut := ⟨17038,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17038 : AnnotatedLeaf := [⟨⟨66093667145298187,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨4715683136306944,[0, 2, 12, 1, 7, 10]⟩,.terminal⟩,⟨⟨1248243756322804,[0, 2, 1, 7, 10]⟩,.terminal⟩]
def t17038 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c17041 : Cut := ⟨17041,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f17041 : AnnotatedLeaf := [⟨⟨17799079249569579,[0, 11, 5, 3, 7]⟩,.terminal⟩,⟨⟨17117309998517020,[0, 11, 5, 9, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨37141204789841336,[0, 5, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t17041 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c17048 : Cut := ⟨17048,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f17048 : AnnotatedLeaf := [⟨⟨32468526485631672,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8888045826046190,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30701021726250072,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17048 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c17054 : Cut := ⟨17054,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17054 : AnnotatedLeaf := [⟨⟨16103378673771054,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22012324048755667,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨33941891315401214,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t17054 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c16616,c16861,c16890,c16970,c17038,c17041,c17048,c17054]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16616,t16616,c16616.box),(f16861,t16861,c16861.box),(f16890,t16890,c16890.box),(f16970,t16970,c16970.box),(f17038,t17038,c17038.box),(f17041,t17041,c17041.box),(f17048,t17048,c17048.box),(f17054,t17054,c17054.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16616 : FifthStrict.CornerKernel.rawCheck f16616 t16616 c16616.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16616 : StrictCut c16616 := physical c16616 f16616 t16616 check16616
theorem check16861 : FifthStrict.CornerKernel.rawCheck f16861 t16861 c16861.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16861 : StrictCut c16861 := physical c16861 f16861 t16861 check16861
theorem check16890 : FifthStrict.CornerKernel.rawCheck f16890 t16890 c16890.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16890 : StrictCut c16890 := physical c16890 f16890 t16890 check16890
theorem check16970 : FifthStrict.CornerKernel.rawCheck f16970 t16970 c16970.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16970 : StrictCut c16970 := physical c16970 f16970 t16970 check16970
theorem check17038 : FifthStrict.CornerKernel.rawCheck f17038 t17038 c17038.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17038 : StrictCut c17038 := physical c17038 f17038 t17038 check17038
theorem check17041 : FifthStrict.CornerKernel.rawCheck f17041 t17041 c17041.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17041 : StrictCut c17041 := physical c17041 f17041 t17041 check17041
theorem check17048 : FifthStrict.CornerKernel.rawCheck f17048 t17048 c17048.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17048 : StrictCut c17048 := physical c17048 f17048 t17048 check17048
theorem check17054 : FifthStrict.CornerKernel.rawCheck f17054 t17054 c17054.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17054 : StrictCut c17054 := physical c17054 f17054 t17054 check17054
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16616
  · exact area16861
  · exact area16890
  · exact area16970
  · exact area17038
  · exact area17041
  · exact area17048
  · exact area17054
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0275

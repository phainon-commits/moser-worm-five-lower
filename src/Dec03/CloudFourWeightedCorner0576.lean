import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0576
def c16610 : Cut := ⟨16610,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f16610 : AnnotatedLeaf := [⟨⟨3679487664619713,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19500879176019702,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17503056366528880,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16090458386859163,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15283712443900475,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16610 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c16620 : Cut := ⟨16620,[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f16620 : AnnotatedLeaf := [⟨⟨507061434460087,[0, 6, 7, 8, 11, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13688348996305375,[0, 9, 7, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨34860486931771488,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4577998440118311,[7, 10, 1, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18423698235272673,[0, 9, 6, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t16620 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c16768 : Cut := ⟨16768,[(70447617613949886,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f16768 : AnnotatedLeaf := [⟨⟨543158614642854,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33398678983908909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨520573026482794,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15578961142370175,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22016222270523201,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t16768 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c16775 : Cut := ⟨16775,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f16775 : AnnotatedLeaf := [⟨⟨18518679746298367,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8165145163568059,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨122835787922921,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨11349955567940465,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨33900977772198121,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t16775 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c16995 : Cut := ⟨16995,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f16995 : AnnotatedLeaf := [⟨⟨22897197982885344,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22265396349842445,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3491321648016351,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14502401376008329,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8901276681175465,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t16995 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def c16999 : Cut := ⟨16999,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f16999 : AnnotatedLeaf := [⟨⟨22897197982885344,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22265396349842445,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3491321648016351,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14502401376008329,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8901276681175465,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t16999 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)
def c17286 : Cut := ⟨17286,[(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17286 : AnnotatedLeaf := [⟨⟨4185697523446731,[0, 7, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7846378516291709,[2, 10, 1, 5, 4, 0, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8565411271956105,[9, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨11467310666728172,[0, 7, 2, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39992796059505216,[0, 7, 8, 1, 5, 4]⟩,.terminal⟩]
def t17286 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c17531 : Cut := ⟨17531,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17531 : AnnotatedLeaf := [⟨⟨1509716627040686,[0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17653609811071374,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9927719526192803,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17259016661512158,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨25707531412110913,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17531 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)
def cuts : List Cut := [c16610,c16620,c16768,c16775,c16995,c16999,c17286,c17531]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16610,t16610,c16610.box),(f16620,t16620,c16620.box),(f16768,t16768,c16768.box),(f16775,t16775,c16775.box),(f16995,t16995,c16995.box),(f16999,t16999,c16999.box),(f17286,t17286,c17286.box),(f17531,t17531,c17531.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16610 : FifthStrict.CornerKernel.rawCheck f16610 t16610 c16610.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16610 : StrictCut c16610 := physical c16610 f16610 t16610 check16610
theorem check16620 : FifthStrict.CornerKernel.rawCheck f16620 t16620 c16620.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16620 : StrictCut c16620 := physical c16620 f16620 t16620 check16620
theorem check16768 : FifthStrict.CornerKernel.rawCheck f16768 t16768 c16768.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16768 : StrictCut c16768 := physical c16768 f16768 t16768 check16768
theorem check16775 : FifthStrict.CornerKernel.rawCheck f16775 t16775 c16775.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16775 : StrictCut c16775 := physical c16775 f16775 t16775 check16775
theorem check16995 : FifthStrict.CornerKernel.rawCheck f16995 t16995 c16995.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16995 : StrictCut c16995 := physical c16995 f16995 t16995 check16995
theorem check16999 : FifthStrict.CornerKernel.rawCheck f16999 t16999 c16999.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16999 : StrictCut c16999 := physical c16999 f16999 t16999 check16999
theorem check17286 : FifthStrict.CornerKernel.rawCheck f17286 t17286 c17286.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17286 : StrictCut c17286 := physical c17286 f17286 t17286 check17286
theorem check17531 : FifthStrict.CornerKernel.rawCheck f17531 t17531 c17531.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17531 : StrictCut c17531 := physical c17531 f17531 t17531 check17531
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16610
  · exact area16620
  · exact area16768
  · exact area16775
  · exact area16995
  · exact area16999
  · exact area17286
  · exact area17531
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0576

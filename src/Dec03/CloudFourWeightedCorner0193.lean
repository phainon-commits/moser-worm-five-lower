import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0193
def c8135 : Cut := ⟨8135,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8135 : AnnotatedLeaf := [⟨⟨9976556354355783,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4618427227140845,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12815919196985211,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5904905033625272,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15139922956005881,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23601863269814942,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8135 : CornerProof.Search := (.branch (1,3) .done .done)
def c8274 : Cut := ⟨8274,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8274 : AnnotatedLeaf := [⟨⟨3703839020442185,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨388771760652080,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨17967992338057647,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨12861803730670387,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36698869376949132,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨436317811156502,[0, 9, 7, 2, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t8274 : CornerProof.Search := (.branch (0,3) .done .done)
def c8276 : Cut := ⟨8276,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8276 : AnnotatedLeaf := [⟨⟨3703839020442185,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨388771760652080,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨17967992338057647,[0, 2, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨12861803730670387,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36698869376949132,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨436317811156502,[0, 9, 7, 2, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t8276 : CornerProof.Search := (.branch (0,3) .done .done)
def c8409 : Cut := ⟨8409,[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f8409 : AnnotatedLeaf := [⟨⟨1956140227530631,[4, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6553699498762072,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14188159937791182,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34419673193953070,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4350718056519173,[4, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10589203123371804,[4, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t8409 : CornerProof.Search := (.branch (2,3) .done .done)
def c8475 : Cut := ⟨8475,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8475 : AnnotatedLeaf := [⟨⟨6819775479396446,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨411071496336591,[0, 6, 2, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4296948823963260,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22574830321558163,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11960649874364992,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25994318042308481,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t8475 : CornerProof.Search := (.branch (2,0) .done .done)
def c8567 : Cut := ⟨8567,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
def f8567 : AnnotatedLeaf := [⟨⟨9841651043728489,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8938031233343547,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨22537479821611876,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨15959770667036481,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5920248605586584,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8860412666620955,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t8567 : CornerProof.Search := (.branch (0,0) .done .done)
def c8745 : Cut := ⟨8745,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8745 : AnnotatedLeaf := [⟨⟨14425697868594806,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20259419072662549,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2327647565111976,[2, 10, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨13681270936646566,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10642056287734714,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10721502307177321,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8745 : CornerProof.Search := (.branch (1,3) .done .done)
def c8897 : Cut := ⟨8897,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f8897 : AnnotatedLeaf := [⟨⟨17532338915450514,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10182547182465216,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4211626583996080,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4613762290555759,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14994044806688415,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20523274258771949,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩]
def t8897 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c8135,c8274,c8276,c8409,c8475,c8567,c8745,c8897]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8135,t8135,c8135.box),(f8274,t8274,c8274.box),(f8276,t8276,c8276.box),(f8409,t8409,c8409.box),(f8475,t8475,c8475.box),(f8567,t8567,c8567.box),(f8745,t8745,c8745.box),(f8897,t8897,c8897.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8135 : FifthStrict.CornerKernel.rawCheck f8135 t8135 c8135.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8135 : StrictCut c8135 := physical c8135 f8135 t8135 check8135
theorem check8274 : FifthStrict.CornerKernel.rawCheck f8274 t8274 c8274.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8274 : StrictCut c8274 := physical c8274 f8274 t8274 check8274
theorem check8276 : FifthStrict.CornerKernel.rawCheck f8276 t8276 c8276.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8276 : StrictCut c8276 := physical c8276 f8276 t8276 check8276
theorem check8409 : FifthStrict.CornerKernel.rawCheck f8409 t8409 c8409.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8409 : StrictCut c8409 := physical c8409 f8409 t8409 check8409
theorem check8475 : FifthStrict.CornerKernel.rawCheck f8475 t8475 c8475.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8475 : StrictCut c8475 := physical c8475 f8475 t8475 check8475
theorem check8567 : FifthStrict.CornerKernel.rawCheck f8567 t8567 c8567.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8567 : StrictCut c8567 := physical c8567 f8567 t8567 check8567
theorem check8745 : FifthStrict.CornerKernel.rawCheck f8745 t8745 c8745.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8745 : StrictCut c8745 := physical c8745 f8745 t8745 check8745
theorem check8897 : FifthStrict.CornerKernel.rawCheck f8897 t8897 c8897.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8897 : StrictCut c8897 := physical c8897 f8897 t8897 check8897
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8135
  · exact area8274
  · exact area8276
  · exact area8409
  · exact area8475
  · exact area8567
  · exact area8745
  · exact area8897
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0193

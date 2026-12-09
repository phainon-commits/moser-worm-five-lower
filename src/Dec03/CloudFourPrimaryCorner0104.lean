import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0104
def c283 : Cut := ⟨283,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18484099451034754,-16318180760227671),(-14432489729178446,-12916323731298583),(-5161090585321451,-2719696793371279),(-2152720621883098,-1035277394276764)]⟩
def f283 : AnnotatedLeaf := [⟨⟨28823968652797184,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨25445199409464832,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨17788425975665920,[0, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t283 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c284 : Cut := ⟨284,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18357796900205074,-16318180760227671),(-14332856414478143,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-1099093040708634)]⟩
def f284 : AnnotatedLeaf := [⟨⟨28823968652797184,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨25445199409464832,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨17788425975665920,[0, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t284 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c296 : Cut := ⟨296,[(66026219018932111,70742377520284405),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6364427906172874,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6146069617231919),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f296 : AnnotatedLeaf := [⟨⟨60867080847406592,[4, 5, 1, 7]⟩,.terminal⟩,⟨⟨10382896647491328,[4, 2, 1, 11, 12]⟩,.terminal⟩,⟨⟨807616543030016,[4, 2, 1, 12]⟩,.terminal⟩]
def t296 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c577 : Cut := ⟨577,[(4716158501352293,5895198126690366),(124683440379501259,125567720098504814),(0,3537118876014220),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(9149062643003162,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f577 : AnnotatedLeaf := [⟨⟨36001216709351424,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6438486068100864,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29617891260475648,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t577 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c918 : Cut := ⟨918,[(61310060517579817,61899580330248853),(336026293221350912,337794852659358022),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1345450388676937),(-9518938776799475,-8159090380113836),(-4116051548780368,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f918 : AnnotatedLeaf := [⟨⟨24066496668613376,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27909673508730112,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨20081423860584448,[2, 1, 8, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t918 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
def c1042 : Cut := ⟨1042,[(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10412783507082430),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f1042 : AnnotatedLeaf := [⟨⟨39814648675631360,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16382044870195456,[7, 1, 8, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15860900492101120,[0, 7, 1, 4, 5]⟩,.terminal⟩]
def t1042 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c1071 : Cut := ⟨1071,[(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8610882487532388,10316410077936403),(-16318180760227671,-14958332363542032),(12916323731298582,13436068671910694),(-5439393586742557,-2719696793371279),(246467956375149,2152720621883097)]⟩
def f1071 : AnnotatedLeaf := [⟨⟨29473193215324416,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨29376576013447680,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨13207824809155840,[2, 7, 1, 4, 5]⟩,.terminal⟩]
def t1071 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done .done)))
def c1153 : Cut := ⟨1153,[(66615738831601147,67205258644270184),(337794852659358022,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f1153 : AnnotatedLeaf := [⟨⟨33876948298227456,[6, 2, 7, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3208219539506944,[6, 2, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34972426200193536,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1153 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c283,c284,c296,c577,c918,c1042,c1071,c1153]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f283,t283,c283.box),(f284,t284,c284.box),(f296,t296,c296.box),(f577,t577,c577.box),(f918,t918,c918.box),(f1042,t1042,c1042.box),(f1071,t1071,c1071.box),(f1153,t1153,c1153.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check283 : FifthStrict.CornerKernel.rawCheck f283 t283 c283.box = true := check_of_batch batchCheckOK 0 rfl
theorem area283 : StrictCut c283 := physical c283 f283 t283 check283
theorem check284 : FifthStrict.CornerKernel.rawCheck f284 t284 c284.box = true := check_of_batch batchCheckOK 1 rfl
theorem area284 : StrictCut c284 := physical c284 f284 t284 check284
theorem check296 : FifthStrict.CornerKernel.rawCheck f296 t296 c296.box = true := check_of_batch batchCheckOK 2 rfl
theorem area296 : StrictCut c296 := physical c296 f296 t296 check296
theorem check577 : FifthStrict.CornerKernel.rawCheck f577 t577 c577.box = true := check_of_batch batchCheckOK 3 rfl
theorem area577 : StrictCut c577 := physical c577 f577 t577 check577
theorem check918 : FifthStrict.CornerKernel.rawCheck f918 t918 c918.box = true := check_of_batch batchCheckOK 4 rfl
theorem area918 : StrictCut c918 := physical c918 f918 t918 check918
theorem check1042 : FifthStrict.CornerKernel.rawCheck f1042 t1042 c1042.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1042 : StrictCut c1042 := physical c1042 f1042 t1042 check1042
theorem check1071 : FifthStrict.CornerKernel.rawCheck f1071 t1071 c1071.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1071 : StrictCut c1071 := physical c1071 f1071 t1071 check1071
theorem check1153 : FifthStrict.CornerKernel.rawCheck f1153 t1153 c1153.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1153 : StrictCut c1153 := physical c1153 f1153 t1153 check1153
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area283
  · exact area284
  · exact area296
  · exact area577
  · exact area918
  · exact area1042
  · exact area1071
  · exact area1153
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0104

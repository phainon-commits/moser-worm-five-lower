import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0084
def c1161 : Cut := ⟨1161,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f1161 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t1161 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c1170 : Cut := ⟨1170,[(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f1170 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t1170 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
def c1187 : Cut := ⟨1187,[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]⟩
def f1187 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t1187 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c1188 : Cut := ⟨1188,[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13769033123017091,14958332363542030),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-625758234688531)]⟩
def f1188 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 3 true (.side 7 true) .terminal (.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal))⟩]
def t1188 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c1201 : Cut := ⟨1201,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f1201 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1201 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done))
def c1213 : Cut := ⟨1213,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-14680658244772891,-12916323731298583),(0,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f1213 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1213 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done))
def c1228 : Cut := ⟨1228,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6670181248042728),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f1228 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t1228 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c1241 : Cut := ⟨1241,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10508264142638327,-9111175480633960),(2719696793371278,5439393586742556),(-2152720621883098,-313831718737447)]⟩
def f1241 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1241 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c1161,c1170,c1187,c1188,c1201,c1213,c1228,c1241]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1161,t1161,c1161.box),(f1170,t1170,c1170.box),(f1187,t1187,c1187.box),(f1188,t1188,c1188.box),(f1201,t1201,c1201.box),(f1213,t1213,c1213.box),(f1228,t1228,c1228.box),(f1241,t1241,c1241.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1161 : FifthStrict.CornerKernel.rawCheck f1161 t1161 c1161.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1161 : StrictCut c1161 := physical c1161 f1161 t1161 check1161
theorem check1170 : FifthStrict.CornerKernel.rawCheck f1170 t1170 c1170.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1170 : StrictCut c1170 := physical c1170 f1170 t1170 check1170
theorem check1187 : FifthStrict.CornerKernel.rawCheck f1187 t1187 c1187.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1187 : StrictCut c1187 := physical c1187 f1187 t1187 check1187
theorem check1188 : FifthStrict.CornerKernel.rawCheck f1188 t1188 c1188.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1188 : StrictCut c1188 := physical c1188 f1188 t1188 check1188
theorem check1201 : FifthStrict.CornerKernel.rawCheck f1201 t1201 c1201.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1201 : StrictCut c1201 := physical c1201 f1201 t1201 check1201
theorem check1213 : FifthStrict.CornerKernel.rawCheck f1213 t1213 c1213.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1213 : StrictCut c1213 := physical c1213 f1213 t1213 check1213
theorem check1228 : FifthStrict.CornerKernel.rawCheck f1228 t1228 c1228.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1228 : StrictCut c1228 := physical c1228 f1228 t1228 check1228
theorem check1241 : FifthStrict.CornerKernel.rawCheck f1241 t1241 c1241.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1241 : StrictCut c1241 := physical c1241 f1241 t1241 check1241
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1161
  · exact area1170
  · exact area1187
  · exact area1188
  · exact area1201
  · exact area1213
  · exact area1228
  · exact area1241
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0084

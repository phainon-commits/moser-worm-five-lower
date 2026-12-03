import Dec03.WriteStep12
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def bad13 : List Key := [(0,8524,1,1),(0,8524,1,2),(15,761,21,1),(15,761,22,1),(15,761,35,1),(270,17947,3,2),(270,17947,3,3),(270,17947,4,1),(270,17947,7,1),(286,2373,1,1),(286,2373,1,2),(337,161,4,1),(337,161,4,2),(609,1880,1,1),(609,1880,2,1),(768,19076,1,1),(768,19076,1,2)]
theorem w_editGreat321_00 : goodWrites editGreat321_00 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_01 : goodWrites editGreat321_01 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_02 : goodWrites editGreat321_02 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_03 : goodWrites editGreat321_03 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_04 : goodWrites editGreat321_04 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_05 : goodWrites editGreat321_05 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_06 : goodWrites editGreat321_06 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_07 : goodWrites editGreat321_07 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_08 : goodWrites editGreat321_08 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_09 : goodWrites editGreat321_09 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_10 : goodWrites editGreat321_10 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_11 : goodWrites editGreat321_11 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_12 : goodWrites editGreat321_12 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_13 : goodWrites editGreat321_13 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_14 : goodWrites editGreat321_14 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_15 : goodWrites editGreat321_15 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_16 : goodWrites editGreat321_16 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_17 : goodWrites editGreat321_17 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem w_editGreat321_18 : goodWrites editGreat321_18 bad13 := checkRows_sound _ _ [] (by decide +kernel)
theorem pos13 : goodWrites editsGreat321 bad13 := (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append (good_append w_editGreat321_00 w_editGreat321_01) w_editGreat321_02) w_editGreat321_03) w_editGreat321_04) w_editGreat321_05) w_editGreat321_06) w_editGreat321_07) w_editGreat321_08) w_editGreat321_09) w_editGreat321_10) w_editGreat321_11) w_editGreat321_12) w_editGreat321_13) w_editGreat321_14) w_editGreat321_15) w_editGreat321_16) w_editGreat321_17) w_editGreat321_18)
theorem carry13 : carries bad12 bad13 editsGreat321 = true := by decide +kernel
def led13 : Ledger := applyEdits editsGreat321 led12
theorem pass13 : passes led13 bad13 := pass_step led12 bad12 bad13 editsGreat321 pass12 pos13 carry13
#print axioms pass13
end FifthStrict.Endpoint

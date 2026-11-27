import DataRow15
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem pc15_0 : (List.range' 0 64).all (pathOk row15)=true := by rfl
private theorem pc15_64 : (List.range' 64 64).all (pathOk row15)=true := by rfl
private theorem pc15_128 : (List.range' 128 64).all (pathOk row15)=true := by rfl
private theorem pc15_192 : (List.range' 192 64).all (pathOk row15)=true := by rfl
private theorem pc15_256 : (List.range' 256 64).all (pathOk row15)=true := by rfl
private theorem pc15_320 : (List.range' 320 64).all (pathOk row15)=true := by rfl
private theorem pc15_384 : (List.range' 384 64).all (pathOk row15)=true := by rfl
private theorem pc15_448 : (List.range' 448 64).all (pathOk row15)=true := by rfl
private theorem pc15_512 : (List.range' 512 64).all (pathOk row15)=true := by rfl
private theorem pc15_576 : (List.range' 576 64).all (pathOk row15)=true := by rfl
private theorem pc15_640 : (List.range' 640 64).all (pathOk row15)=true := by rfl
private theorem pc15_704 : (List.range' 704 64).all (pathOk row15)=true := by rfl
private theorem pc15_768 : (List.range' 768 64).all (pathOk row15)=true := by rfl
private theorem pc15_832 : (List.range' 832 64).all (pathOk row15)=true := by rfl
private theorem pc15_896 : (List.range' 896 64).all (pathOk row15)=true := by rfl
private theorem pc15_960 : (List.range' 960 12).all (pathOk row15)=true := by rfl
theorem checkedPath15 : ∀ i<972, (pathOk row15) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound pc15_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound pc15_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound pc15_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound pc15_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound pc15_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound pc15_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound pc15_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound pc15_448 (by omega) (by omega)
  by_cases h512 : i<576
  · exact chunk_sound pc15_512 (by omega) (by omega)
  by_cases h576 : i<640
  · exact chunk_sound pc15_576 (by omega) (by omega)
  by_cases h640 : i<704
  · exact chunk_sound pc15_640 (by omega) (by omega)
  by_cases h704 : i<768
  · exact chunk_sound pc15_704 (by omega) (by omega)
  by_cases h768 : i<832
  · exact chunk_sound pc15_768 (by omega) (by omega)
  by_cases h832 : i<896
  · exact chunk_sound pc15_832 (by omega) (by omega)
  by_cases h896 : i<960
  · exact chunk_sound pc15_896 (by omega) (by omega)
  exact chunk_sound pc15_960 (by omega) (by omega)

theorem checkedBalls15 : ∀ b≤5, getB row15 b=ball row15 b := by
  intro b hb
  interval_cases b <;> rfl

end StanleyGraph
